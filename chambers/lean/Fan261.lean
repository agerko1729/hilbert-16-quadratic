import Sweep261

/-! Near a stationary ray the first cuts are uniformly bounded.
Closest-cut radii form a continuous graph on a small interval. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f : Coeff} {K : Set Plane} {p : Plane} {r x : ℝ}

theorem Sweep.rim_closed (h : Sweep f K) : IsClosed (rim K) := by
  have he : rim K = K ∩ closure (inner K) := by
    ext v
    exact ⟨fun hp => ⟨hp.1,Guard.rim_closure hp⟩,fun hp => ⟨hp.1,fun _ hs => h.clear_open_chord hp.2 hs⟩⟩
  rw [he]
  exact h.closed.inter isClosed_closure

theorem Sweep.point (h : Sweep f K) (hp : p ≠ 0) (hd : spin f ((2:ℝ) • p) < 0) :
    ∃ x ∈ Ioc (0:ℝ) 2, x • p ∈ rim K := by
  have hm : (2:ℝ) • p ∉ inner K := fun hm =>
    hd.not_gt (h.positive hm (smul_ne_zero (by norm_num) hp))
  change ¬∀ r ∈ Icc (0:ℝ) 1, r • (2:ℝ) • p ∉ K at hm
  push Not at hm
  obtain ⟨s,hs,hq⟩ := hm
  rw [smul_smul] at hq
  have hc : Continuous (fun r : ℝ => r • p) := by fun_prop
  let S := Icc (0:ℝ) 2 ∩ (fun r : ℝ => r • p) ⁻¹' K
  have hS : IsCompact S := isCompact_Icc.inter_right (h.closed.preimage hc)
  obtain ⟨r,⟨hr,hr'⟩,hb⟩ := hS.exists_isLeast ⟨s*2,⟨by linarith only [hs.1],by linarith only [hs.2]⟩,hq⟩
  have h₀ : 0 < r := lt_of_le_of_ne hr.1 (by rintro rfl; exact h.nonzero hr' (zero_smul _ _))
  refine ⟨r,⟨h₀,hr.2⟩,hr',?_⟩
  intro t ht he
  rw [smul_smul] at he
  have hlt := mul_lt_of_lt_one_left h₀ ht.2
  exact hlt.not_ge (hb ⟨⟨mul_nonneg ht.1 h₀.le,hlt.le.trans hr.2⟩,he⟩)

namespace Face
variable (B : Face)

structure Fan (K : Set Plane) where
  R : ℝ → ℝ
  pos : ∀ t, 0 < R t
  cont : Continuous R
  near : ∀ᶠ t in 𝓝 0, B.point t (R t) ∈ rim K

theorem unique_cut {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : B.point r a ∈ rim K) (hq : B.point r b ∈ rim K) : a = b := by
  rw [B.ratio_eq hb.ne'] at hp
  exact (div_eq_one_iff_eq hb.ne').mp (rim_eq hq hp (div_pos ha hb))

theorem fan (h : Sweep f K) (hv : vel f B.e = 0) : Nonempty (B.Fan K) := by
  have hn : spin f (B.point 0 2) < 0 := by
    rw [show B.point 0 2 = (2:ℝ) • B.e by simp [←B.mid,point],h.toRotor.scale]
    have he : spin f B.e = 0 := by simp [spin,wedge,hv]
    rw [h.toRotor.total] at he
    linarith only [he,h.rot _ B.nonzero]
  have hc : Continuous (fun r => spin f (B.point r 2)) :=
    (spin_cont f).comp ((continuous_const (y:=(2:ℝ))).smul B.cont_dir)
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.continuousAt.eventually_lt continuousAt_const hn)
  let u := fun t => max (a/2) (min t (b/2))
  have hu : Continuous u := by unfold u; fun_prop
  have ht (t : ℝ) : u t ∈ Ioo a b := by
    exact ⟨lt_of_lt_of_le (by linarith only [hab.1]) (le_max_left _ _),
      max_lt (by linarith only [hab.1,hab.2]) ((min_le_right _ _).trans_lt (by linarith only [hab.2]))⟩
  choose R hp hq using fun t => h.point (B.dir_ne (u t)) (hs (ht t))
  have hm (t : ℝ) : B.point (u t) (R t) ∈ rim K := hq t
  refine ⟨⟨R,fun t => (hp t).1,?_,?_⟩⟩
  · have hP : Continuous (fun w : ℝ × ℝ => B.point (u w.1) w.2) :=
      continuous_snd.smul (B.cont_dir.comp (hu.comp continuous_fst))
    apply continuous_iff_continuousAt.mpr
    intro t A hA
    have hh : ∀ᶠ s in 𝓝 t, ∀ x ∈ Icc (0:ℝ) 2, B.point (u s) x ∈ rim K → x ∈ A := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro x hx
      by_cases he : B.point (u t) x ∈ rim K
      · have hx' : 0 < x := hx.1.lt_of_ne (by rintro rfl; exact h.nonzero he.1 (zero_smul _ _))
        have he' : x = R t := B.unique_cut hx' (hp _).1 he (hm _)
        have ha : A ∈ 𝓝 x := he'.symm ▸ hA
        filter_upwards [(continuous_snd.continuousAt (x:=(t,x))).preimage_mem_nhds ha] with w hw _
        exact hw
      filter_upwards [(hP.continuousAt (x:=(t,x))).preimage_mem_nhds
        (h.rim_closed.isOpen_compl.mem_nhds he)] with w hw he
      exact (hw he).elim
    exact hh.mono fun t ht => ht _ ⟨(hp _).1.le,(hp _).2⟩ (hm t)
  filter_upwards [Ioo_mem_nhds (show a/2 < 0 by linarith only [hab.1]) (half_pos hab.2)] with t ht
  have he : u t = t := by unfold u; rw [min_eq_left ht.2.le,max_eq_right ht.1.le]
  simpa only [he] using hm t

end Face
end Chambers.Wheel