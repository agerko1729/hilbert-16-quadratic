import GlideBoost261

/-! Handling a zero shear parameter by openness, with the
off-axis ordinate held fixed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Pair
open Chambers.Affine Wheel AlignTrio
open Duet (L R)
variable (a : Pair) {y : ℝ}

theorem straddled (h : a.Good) (hy : a.Deep y) (he : |a.β| < a.charge y)
    (hs : a.T y < 0) (hf : a.off y ∈ U) (ho : NoOrbit (a.off y)) (ht : angularTag (a.off y) = 3)
    (ha : a.angles y < 0) : Reached (a.off y) := by
  by_cases hm : a.μ = 0
  swap
  · exact a.mixed_reach h hm hy he hs hf ho ht ha
  let b := fun s : ℝ => {a with μ := s}
  have hb : b 0 = a := by simp [b,←hm]
  have hc : Continuous (fun x => (b x).off y) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [off,form,charge,A,B,cross,b] <;> fun_prop
  have hj : ∀ᶠ x in 𝓝 (0:ℝ), JoinedIn U (a.off y) ((b x).off y) := by
    have hv := hc.tendsto 0
    rw [hb] at hv
    exact hv.eventually (Duet.Hyper.near_join hf)
  have h₁ : Continuous (fun x => (b x).A+(b x).cross*y^2) := by unfold A cross b; fun_prop
  have h₂ : Continuous (fun x => (b x).charge y) := by unfold charge A B cross b; fun_prop
  have h₃ : Continuous (fun x => (b x).T y) := by
    apply Zeros.tr_continuous.comp
      (hc.prodMk (show Continuous (fun x => (b x).point y) by unfold point b; fun_prop))
  have h₄ : Continuous (fun x => (b x).angles y) := by unfold angles point ang hom form b; fun_prop
  have h₅ : ∀ᶠ x in 𝓝 (0:ℝ), (b x).Deep y ∧ |(b x).β| < (b x).charge y ∧
      (b x).T y < 0 ∧ (b x).angles y < 0 := by
    rw [←hb] at hy he hs ha
    filter_upwards [h₁.continuousAt.eventually_lt continuousAt_const hy.2,
      continuousAt_const.eventually_lt h₂.continuousAt he,h₃.continuousAt.eventually_lt continuousAt_const hs,
      h₄.continuousAt.eventually_lt continuousAt_const ha] with x hx he hs ha
    exact ⟨⟨hy.1,hx⟩,he,hs,ha⟩
  obtain ⟨x,hx,hj,hy,he,hs,ha⟩ := (eventually_mem_nhdsWithin.and
    ((hj.and h₅).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))).exists
  have ht' := (tags_eq (mk_eq_of_joined hj.joined_subtype)).1.symm.trans ht
  exact ((b x).mixed_reach h (show 0<x from hx).ne' hy he hs hj.target_mem
    (Duet.Hyper.vacancy hj ho) ht' ha).transport hj

end Chambers.Twin.Pair

namespace Chambers.AlignTrio
open Chambers.Affine Wheel
open Duet (L R)
variable {f : Coeff} {p q r : Plane}

theorem boost (hf : f ∈ U) (ho : NoOrbit f) (ht : angularTag f = 3)
    (hp : Correct f p r) (hq : Correct f q r) (ha : ang f (r-p)*ang f (r-q) < 0) :
    Reached f := by
  have hn : p ≠ q := by rintro rfl; exact ha.not_ge (mul_self_nonneg _)
  have hs : 2 ≤ (Zeros.sources f).ncard := by
    rw [←ncard_pair hn]
    exact ncard_le_ncard (insert_subset hp.1 (singleton_subset_iff.mpr hq.1))
      ((Zeros.finite (regular_of_mem hf) (simple_of_mem hf)).subset fun _ h => h.1)
  obtain ⟨a,e,h,he,hj,M,u,hm⟩ := Twin.normalize_frame hf hs
  let T := fun v => act M v+u
  have hr : T r ∈ Zeros.sinks (a.form e) :=
    ⟨(frame_zeros hm _).mpr hp.2.1,(hm.eigenvalues r).2.symm ▸ hp.2.2.1,(hm.eigenvalues r).1.symm ▸ hp.2.2.2⟩
  obtain ⟨y,hy,rfl,he'⟩ := a.sink h he hr
  have hv (v : Plane) (hv : v ∈ Zeros.sources f) : T v = L ∨ T v = R := by
    have hu : T v ∈ Zeros.sources (a.off y) := Twin.source_push hv hm
    rcases a.positive h hy hu.1 hu.2.1.le with hl|hl|hl
    · exact .inl hl
    · exact .inr hl
    rw [hl,←he'] at hu
    exact (hu.2.2.not_gt hr.2.2).elim
  have hw (v : Plane) : ang (a.off y) (a.point y-T v) = determinant M*ang f (r-v) := by
    rw [←he',show T r-T v = act M (r-v) by unfold T; rw [act_sub]; abel]
    exact hm.angular _
  have hh : ang (a.off y) (a.point y-T p)*ang (a.off y) (a.point y-T q) < 0 := by
    rw [hw,hw,mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hm.nonsingular) ha
  have hn' : T p ≠ T q := by intro he; rw [he] at hh; exact hh.not_ge (mul_self_nonneg _)
  have hsign : a.angles y < 0 := by
    rw [a.angles_eq y (a.charge y)]
    rcases hv _ hp.1 with hs|hs <;> rcases hv _ hq.1 with ht|ht
    all_goals rw [hs,ht] at hh hn'
    · exact (hn' rfl).elim
    · exact hh
    · rwa [mul_comm] at hh
    exact (hn' rfl).elim
  have ht' := (tags_eq (mk_eq_of_joined hj.joined_subtype)).1.symm.trans ht
  rw [he'] at hr
  exact (a.straddled h hy he hr.2.2 hj.target_mem (Duet.Hyper.vacancy hj ho) ht' hsign).transport hj

end Chambers.AlignTrio