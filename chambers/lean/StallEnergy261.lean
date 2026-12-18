import NoDown261
import FourCycles.CommonWidths

/-! Energy comparison at a saddle turn. Only the initial
velocities must be strictly positive. Interior stops of either
graph are allowed. -/
open Function Filter Set
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Energy
variable {H K F J : ℝ → ℝ} {a b k : ℝ}

theorem no_down (hc : ContinuousOn H (Icc a b)) (hab : a<b) (ha : 0<H a)
    (hd : ∀ t ∈ Ioc a b, H t=0 → 0 < deriv H t) : 0 < H b := by
  by_contra! hn
  let S := {t ∈ Icc a b | H t≤0}
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hc continuousOn_const) (fun _ ht => ht.1)
  obtain ⟨t,⟨ht,hz⟩,hh⟩ := hs.exists_isLeast ⟨b,⟨hab.le,le_rfl⟩,hn⟩
  have h₁ : a<t := lt_of_le_of_ne ht.1 (by rintro rfl;exact ha.not_ge hz)
  have hg : ∀ᶠ s in 𝓝[<] t, 0 < H s ∧ s ∈ Icc a b := by
    filter_upwards [Ioo_mem_nhdsLT h₁] with s h
    have hk : s∈Icc a b := ⟨h.1.le,h.2.le.trans ht.2⟩
    exact ⟨lt_of_not_ge fun hn => h.2.not_ge (hh ⟨hk,hn⟩),hk⟩
  have he : H t=0 := hz.antisymm (ge_of_tendsto
    ((hc t ht).mono_of_mem_nhdsWithin (hg.mono fun _ h => h.2)).tendsto (hg.mono fun _ h => h.1.le))
  obtain ⟨s,hh,hn⟩ := (hg.and (rising_sign (hd _ ⟨h₁,ht.2⟩ he) he).2).exists
  exact hh.1.not_ge hn.le

def E (H : ℝ → ℝ) (t : ℝ) := H t ^ 2 / 2

structure Leg (F H : ℝ → ℝ) (k b : ℝ) : Prop where
  positive : 0<b
  start : 0<H 0
  stop : H b=0
  cont : ContinuousOn H (Icc 0 b)
  sign : ∀ t∈Icc 0 b, 0≤H t
  rate : ∀ t∈Ioo 0 b, HasDerivAt (E H) (k*H t-F t) t

theorem Leg.contE (h : Leg F H k b) : ContinuousOn (E H) (Icc 0 b) := (h.cont.pow 2).div_const _

theorem less {x : ℝ} (hh : 0≤H x) (hk : 0≤K x) : E H x<E K x ↔ H x<K x := by
  unfold E
  constructor <;> intro h <;> nlinarith

theorem Leg.smaller (u : Leg F H k a) (v : Leg J K k b) (he : H 0=K 0)
    (hd : ∀ t∈Ioo 0 (min a b), J t<F t) {x : ℝ} (hx : x∈Ioo 0 (min a b)) : H x<K x := by
  let D := fun t => E K t-E H t
  have hU : Icc 0 x ⊆ Icc 0 a := Icc_subset_Icc_right (le_trans hx.2.le (min_le_left _ _))
  have hV : Icc 0 x ⊆ Icc 0 b := Icc_subset_Icc_right (le_trans hx.2.le (min_le_right _ _))
  have hr (t) (ht : t∈Ioc 0 x) :
      HasDerivAt D (k*(K t-H t)+(F t-J t)) t := by
    obtain ⟨ha,hb⟩ := lt_min_iff.mp (ht.2.trans_lt hx.2)
    convert! (v.rate t ⟨ht.1,hb⟩).fun_sub (u.rate t ⟨ht.1,ha⟩) using 1
    ring
  have hD : ContinuousOn D (Icc 0 x) := (v.contE.mono hV).sub (u.contE.mono hU)
  have hdir (t) (ht : t∈Ioc 0 x) (he : D t=0) : 0 < deriv D t := by
    have h₁ := u.sign t (hU ⟨ht.1.le,ht.2⟩)
    have h₂ := v.sign t (hV ⟨ht.1.le,ht.2⟩)
    have hh : K t=H t := by unfold D E at he;nlinarith
    rw [(hr t ht).deriv,hh,sub_self,mul_zero,zero_add]
    exact sub_pos.mpr (hd t ⟨ht.1,ht.2.trans_lt hx.2⟩)
  apply (less (u.sign _ (hU ⟨hx.1.le,le_rfl⟩)) (v.sign _ (hV ⟨hx.1.le,le_rfl⟩))).mp
  apply sub_pos.mp
  change 0<D x
  by_contra! hn
  have hall (t) (ht : t∈Ioc 0 x) : D t≤0 := by
    rcases eq_or_lt_of_le ht.2 with rfl|ht'
    · exact hn
    exact le_of_not_gt fun h => (no_down (hD.mono (Icc_subset_Icc_left ht.1.le)) ht' h
      (fun s hs => hdir _ ⟨ht.1.trans hs.1,hs.2⟩)).not_ge hn
  let C := 2*|k|/H 0
  have hc : 0≤C := div_nonneg (by positivity) u.start.le
  have hc' : 2*k ≤ C*H 0 := by rw [show C*H 0=2*|k| from div_mul_cancel₀ _ u.start.ne'];linarith [le_abs_self k]
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t<x ∧ H 0 < K t + H t := by
    have hlim := ((v.cont.mono hV).add (u.cont.mono hU)) 0 ⟨le_rfl,hx.1.le⟩
    have hi := hlim.mono_of_mem_nhdsWithin (show Icc 0 x ∈ 𝓝[>] 0 from
      mem_of_superset (Ioo_mem_nhdsGT hx.1) Ioo_subset_Icc_self)
    filter_upwards [Ioo_mem_nhdsGT hx.1, hi.tendsto.eventually (eventually_gt_nhds
      (show H 0 < K 0+H 0 by linarith [v.start]))] with t ht hv
    exact ⟨ht.2,hv⟩
  obtain ⟨m,hm,heq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (show 0<m from hm)
  have hlt := (heq ⟨hr₁,hr₂⟩).1
  let Z := fun t => Real.exp (-C*t)*D t
  have hZ : StrictMonoOn Z (Icc 0 r) := by
    have he : Continuous (fun t => Real.exp (-C*t)) := by fun_prop
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (he.continuousOn.mul (hD.mono (Icc_subset_Icc_right hlt.le)))
    intro t ht
    rw [interior_Icc] at ht
    have hu : t ∈ Ioc 0 x := ⟨ht.1,(ht.2.trans hlt).le⟩
    have hg := heq ⟨ht.1,ht.2.trans hr₂⟩
    have hs : K t ≤ H t := by
      apply le_of_not_gt
      intro hp
      apply (hall _ hu).not_gt
      exact sub_pos.mpr ((less (u.sign t (hU ⟨hu.1.le,hu.2⟩)) (v.sign t (hV ⟨hu.1.le,hu.2⟩))).mpr hp)
    have hp := mul_nonneg (show 0 ≤ C*(K t+H t)-2*k from sub_nonneg.mpr
      (hc'.trans (mul_le_mul_of_nonneg_left hg.2.le hc))) (sub_nonneg.mpr hs)
    have hv : 0 < -C*D t + (k*(K t-H t)+(F t-J t)) := by
      unfold D E
      linarith only [hp,hd _ ⟨hu.1,hu.2.trans_lt hx.2⟩]
    have hd := (((hasDerivAt_id' t).const_mul (-C)).exp.fun_mul (hr t hu))
    change 0<deriv Z t
    rw [show deriv Z t=_ from hd.deriv]
    linarith only [mul_pos (Real.exp_pos (-C*t)) hv]
  have hp := hZ (left_mem_Icc.mpr hr₁.le) (right_mem_Icc.mpr hr₁.le) hr₁
  have hz : Z 0=0 := by simp [Z,D,E,he]
  rw [hz] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hall r ⟨hr₁,hlt.le⟩))

end Chambers.Wheel.Energy
