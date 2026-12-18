import SkiesResolved261

/-! Short eastern steps control the entire affine and
homogeneous sector, uniformly as the middle roots coalesce. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.TiltStep
def Favor (r : Par) (b c : ℝ) := ∀x y s, 0≤s → y<0 → 0<line b c x y s →
  x≠s ∨ y≠ -s → 0<actual r 0 b c x y s
theorem whole {r : Par} {b c : ℝ}
    (h : ∀v∈Metric.sphere (0:Triple) 1,0≤v.2.2 → v.2.1<0 → 0<line b c v.1 v.2.1 v.2.2 →
      v.1≠v.2.2 ∨ v.2.1≠ -v.2.2 → 0<actual r 0 b c v.1 v.2.1 v.2.2) : Favor r b c := by
  intro x y s hs hy hl hd
  let w : Triple := (x,y,s)
  have hp : w≠0 := fun he=>hy.ne (congrArg (fun v:Triple=>v.2.1) he)
  let e := ‖w‖⁻¹
  have he : 0<e := inv_pos.mpr (norm_pos_iff.mpr hp)
  have hi : (e*x,e*y,e*s)∈Metric.sphere (0:Triple) 1 := by
    change e • w∈Metric.sphere 0 1
    simp [e,norm_smul,norm_ne_zero_iff.mpr hp]
  have hz : 0<line b c (e*x) (e*y) (e*s) := by
    rw [show line b c (e*x) (e*y) (e*s)=e*line b c x y s by unfold line;ring]
    exact mul_pos he hl
  have hv : e*x≠e*s ∨ e*y≠ -(e*s) := by
    rw [←mul_neg]
    exact hd.imp (fun hb hh=>hb (mul_left_cancel₀ he.ne' hh)) (fun hb hh=>hb (mul_left_cancel₀ he.ne' hh))
  have hk := h _ hi (mul_nonneg he.le hs) (mul_neg_of_pos_of_neg he hy) hz hv
  rw [homogeneous] at hk;exact pos_of_mul_pos_right hk (pow_nonneg he.le _)

variable {ι : Type*} [TopologicalSpace ι] {i : ι}
variable {r : ι→Par} {b ratio : ι→ℝ}
theorem uniform_east (hr : ContinuousAt r i) (hb : ContinuousAt b i) (hη : ContinuousAt ratio i)
    (h : Origin (r i)) (hB : b i=0) (hc : ratio i=1) :
    ∀ᶠ j in 𝓝 i,0<b j → Favor (r j) (b j) (b j*ratio j) := by
  have ha : ∀ᶠ j in 𝓝 i, ∀v∈Metric.sphere (0:Triple) 1,0<b j → 0≤v.2.2 → v.2.1<0 →
      0<line (b j) (b j*ratio j) v.1 v.2.1 v.2.2 → v.1≠v.2.2 ∨ v.2.1≠ -v.2.2 →
      0<actual (r j) 0 (b j) (b j*ratio j) v.1 v.2.1 v.2.2 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hp : ContinuousAt (fun j:ι×Triple=>j.1) (i,v) := continuousAt_fst
    have hx : ContinuousAt (fun j:ι×Triple=>j.2.1) (i,v) := by fun_prop
    have hy : ContinuousAt (fun j:ι×Triple=>j.2.2.1) (i,v) := by fun_prop
    have hs : ContinuousAt (fun j:ι×Triple=>j.2.2.2) (i,v) := by fun_prop
    have hbc := hb.comp_of_eq hp rfl
    have hcc := hη.comp_of_eq hp rfl
    rcases lt_or_ge v.2.2 0 with he|he
    · exact (hs.eventually_lt continuousAt_const he).mono fun _ hh _ h=>(hh.not_ge h).elim
    rcases lt_or_ge 0 v.2.1 with hf|hf
    · exact (continuousAt_const.eventually_lt hy hf).mono fun _ hh _ _ h=>(hh.not_gt h).elim
    rcases lt_or_ge v.1 0 with hg|hg
    · have hl : ContinuousAt (fun j:ι×Triple=>line (b j.1) (b j.1*ratio j.1) j.2.1 j.2.2.1 j.2.2.2) (i,v) :=
        (hx.add ((hbc.add (hbc.mul hcc)).mul hs)).sub ((hbc.mul (hbc.mul hcc)).mul hy)
      have ht : line (b i) (b i*ratio i) v.1 v.2.1 v.2.2<0 := by simpa [line,hB] using hg
      exact (hl.eventually_lt continuousAt_const ht).mono fun _ hh _ _ _ h=>(hh.not_gt h).elim
    by_cases hh : v.1=0 ∧ v.2.2=0
    · have hY : v.2.1= -1 := by
        have hd := mem_sphere_zero_iff_norm.mp hv
        simp [Prod.norm_def,hh.1,hh.2,Real.norm_eq_abs,abs_of_nonpos hf,neg_nonneg.mpr hf] at hd
        linarith only [hd]
      have hi := uniform_pole (hr.comp_of_eq hp rfl) hbc hcc hx hy hs h hB hc hh.1 hY hh.2
      exact hi.mono fun _ hi hb hs _ _ _=>hi hb hs
    have hh' (u z : ℝ) (hn : u≠0 ∨ z≠0) (hq : (v.1-v.2.2)*z=(v.2.1+v.2.2)*u) :
        0<base (r i) v.1 v.2.2 u z := by
      apply east_pos h.hk h.hp h.hf h.hl h.hc h.hm hg he _ hn
      rcases hg.eq_or_lt with hg|hg
      · have he' : 0<v.2.2 := he.lt_of_ne (fun hw=>hh ⟨hg.symm,hw.symm⟩)
        refine .inr ⟨he',fun hu=>?_⟩
        rw [←hg,hu,mul_zero,zero_sub] at hq
        exact mul_ne_zero (neg_ne_zero.mpr he'.ne') (hn.resolve_left (not_not.mpr hu)) hq
      exact .inl hg
    have ht := surround (n:=fun _=>0) (hr.comp_of_eq hp rfl) continuousAt_const hbc (hbc.mul hcc)
      hx hy hs h.Ep.ne' hB (by change b i*ratio i=0;rw [hB,zero_mul]) hh'
    exact ht.mono fun _ hi _ _ _ _=>hi
  exact ha.mono fun j hi hh=>whole fun v hv=>hi v hv hh
end Chambers.Skies.TiltStep