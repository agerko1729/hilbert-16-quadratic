import Retain261

/-! Two rational circular examples with different leading classes.
In affine coordinates the field is
`(4(x²+y²-1),0) + (15+2s+4x+8sy)(-y,x)`, with s = ±1.
Changing the speed of the standard parametrization traces the
entire invariant unit circle. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Circles

def sys (s : ℝ) : Coeff :=
  ![-4,0,-(15+2*s),4,-4,4-8*s,0,15+2*s,0,4,8*s,0]

def G (z : Space) := z.1.1^2 + z.1.2^2 - z.2^2
def H (s : ℝ) (z : Space) := (15+2*s)*z.2 + 8*s*z.1.2
def B (s : ℝ) (z : Space) := H s z + 4*z.1.1
def signs (s : ℝ) := s = 1 ∨ s = -1

variable {s : ℝ} {p : Plane} {z : Space}

theorem formula (s : ℝ) (z : Space) :
    hom (sys s) z.1 z.2 = (4*G z - B s z*z.1.2, B s z*z.1.1) := by
  ext <;> simp [hom,sys,G,H,B] <;> ring

theorem radial_eq (s : ℝ) (z : Space) : radial (sys s) z = 4*z.1.1*G z := by
  rw [radial,formula]
  ring

open Return Lyap in
theorem trace_eq (s : ℝ) (z : Space) :
    divS (sys s) z = (8+8*s)*z.1.1 - 4*z.1.2 - 4*radial (sys s) z := by
  unfold divS
  simp [homD,e₁,e₂,sys]
  ring

theorem B_pos (hs : signs s) (hw : 0 < z.2) (hg : G z = 0) : 0 < B s z := by
  unfold G at hg
  have hx : -z.2 ≤ z.1.1 := by nlinarith only [hg,hw,sq_nonneg z.1.2]
  have hy : -z.2 ≤ z.1.2 := by nlinarith only [hg,hw,sq_nonneg z.1.1]
  have hy' : z.1.2 ≤ z.2 := by nlinarith only [hg,hw,sq_nonneg z.1.1]
  rcases hs with rfl|rfl <;> unfold B H <;> linarith

def focus : Plane := (0,-1/4)
def other (s : ℝ) : Plane := (0,if s=1 then -4 else 4/3)

theorem classify_zero (hs : signs s) (hv : vel (sys s) p = 0) :
    p = focus ∨ p = other s := by
  have he := (formula s (p,1)).symm.trans hv
  have hh : 4*G (p,1)-B s (p,1)*p.2 = 0 := congrArg Prod.fst he
  have hx : B s (p,1)*p.1 = 0 := congrArg Prod.snd he
  rcases mul_eq_zero.1 hx with hn|hxn
  · rw [hn] at hh
    exact ((B_pos hs (by norm_num) (by linarith : G (p,1) = 0)).ne' hn).elim
  have hy : (p.2-focus.2)*(p.2-(other s).2) = 0 := by
    rcases hs with rfl | rfl
    · norm_num [B,H,G,hxn] at hh
      rw [show (other 1).2 = -4 by norm_num [other]]
      change (p.2-(-1/4))*(p.2-(-4)) = 0
      linear_combination -hh/4
    · norm_num [B,H,G,hxn] at hh
      rw [show (other (-1)).2 = 4/3 by norm_num [other]]
      change (p.2-(-1/4))*(p.2-4/3) = 0
      linear_combination hh/12
  rcases mul_eq_zero.1 hy with hy|hy
  · left; exact Prod.ext hxn (sub_eq_zero.mp hy)
  · right; exact Prod.ext hxn (sub_eq_zero.mp hy)

theorem good_finite (hs : signs s) : ¬ badFinite (sys s) := by
  rintro ⟨p,hp,hd⟩
  rcases classify_zero hs hp with rfl|rfl <;>
    rcases hs with rfl|rfl <;> norm_num [det,tr,sys,focus,other] at hd

theorem good_infinite (hs : signs s) : ¬ badInfinity (sys s) := by
  apply infinity_regular
  · rw [leading_polynomial]
    rcases hs with rfl|rfl <;> norm_num [leadResultant,Binary.resultant,sys]
  · rcases hs with rfl|rfl <;> norm_num [delta,Binary.delta,sys]

theorem tags (hs : signs s) :
    Affine.sigma (sys s) = 1 ∧ leadingTag (sys s) = if s=1 then 2 else 0 := by
  rcases hs with rfl|rfl <;> norm_num [Affine.sigma,angularTag,leadingTag,Binary.angularClass,
    Binary.leadingClass,Binary.resultant,Binary.orient,Binary.delta,sys]

def pt (t : ℝ) : Plane := (Real.cos t,Real.sin t)
def loop : Set Plane := range pt

theorem pt_mem (t : ℝ) : G (pt t,1) = 0 := by simp [G,pt]

theorem unit_iff : p ∈ loop ↔ G (p,1) = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact pt_mem t
  intro h
  unfold G at h
  have hx : -1 ≤ p.1 := by nlinarith only [h,sq_nonneg p.2]
  have hx' : p.1 ≤ 1 := by nlinarith only [h,sq_nonneg p.2]
  let t := Real.arccos p.1
  have hc : Real.cos t = p.1 := Real.cos_arccos hx hx'
  have hh := Real.sin_sq_add_cos_sq t
  rw [hc] at hh
  have he : Real.sin t = p.2 ∨ Real.sin t = -p.2 :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
  rcases he with he|he
  · exact ⟨t,Prod.ext hc he⟩
  · refine ⟨-t,?_⟩
    simp [pt,hc,he]

theorem angular_period : Periodic pt (2*Real.pi) :=
  fun t => Prod.ext (Real.cos_periodic t) (Real.sin_periodic t)

theorem periodic (hs : signs s) : (field (sys s)).PeriodicOrbit loop := by
  let k := fun t => B s (pt t,1)
  have hk : Continuous k := by unfold k B H pt; fun_prop
  have hk' (t) : 0 < k t := B_pos hs (by norm_num) (pt_mem t)
  have hper : Periodic (fun t => (k t)⁻¹) (2*Real.pi) := by
    intro t
    dsimp only [k]
    rw [angular_period t]
  have hpi : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have h := speed_of_periodic (hk.inv₀ (fun t => (hk' t).ne')) (fun t => inv_pos.mpr (hk' t)) hpi hper
  let v := pt ∘ h.iso.symm
  refine ⟨v,?_,⟨h.iso 0,h.iso Real.pi,?_⟩,⟨h.iso (2*Real.pi),?_,?_⟩,?_⟩
  · intro t
    let x := h.iso.symm t
    have hd : HasDerivAt pt (-Real.sin x,Real.cos x) x :=
      (Real.hasDerivAt_cos x).prodMk (Real.hasDerivAt_sin x)
    rw [field_eval]
    change HasDerivAt v (hom (sys s) (pt x) 1) t
    have he := formula s (pt x,1)
    rw [pt_mem x] at he
    change hom (sys s) (pt x) 1 = _ at he
    rw [he]
    have hh := hd.scomp t (h.backwards t)
    convert hh using 1
    ext <;> simp [pt,k,x]
  · norm_num [v,pt]
  · exact h.zero.symm.trans_lt (h.iso.strictMono hpi)
  · intro t
    simp only [v,comp_apply,h.shift hper,angular_period _]
  · exact h.iso.symm.surjective.range_comp _

end Chambers.Circles
