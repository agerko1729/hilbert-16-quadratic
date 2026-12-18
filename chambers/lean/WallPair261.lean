import WallForm261

/-! With two sources at the secant endpoints, the two negative
Jacobian determinants force the transverse square to be positive. -/
open Function Set
noncomputable section
namespace Chambers.Wall
open Chambers.Affine
variable {p : Params} {f : Coeff} {v x y : Plane}

theorem at_zero (p : Params) : det (form p) 0 = p.d ∧ tr (form p) 0 = p.h := by
  simp [form,det,tr]

theorem at_one (p : Params) : det (form p) (1,0) = p.k - p.d ∧ tr (form p) (1,0) = p.h+p.l := by
  simp [form,det,tr]; ring

theorem axis (hx : vel (form p) x = 0) (hn : x ≠ 0) (he : x ≠ (1,0)) :
    R p x = 0 ∧ x.2 ≠ 0 ∧ x.1*(x.1-1)+T p x*x.2+p.u*x.2^2=0 := by
  rw [motion] at hx
  have hf := congrArg Prod.fst hx
  have hs := congrArg Prod.snd hx
  change R p x*x.2=0 at hf
  change x.1*(x.1-1)+T p x*x.2+p.u*x.2^2=0 at hs
  have hh : x.2 ≠ 0 := by
    intro e
    rw [e] at hs
    have hz : x.1*(x.1-1)=0 := by linarith
    rcases mul_eq_zero.mp hz with h|h
    · exact hn (Prod.ext h e)
    exact he (Prod.ext (sub_eq_zero.mp h) e)
  exact ⟨(mul_eq_zero.mp hf).resolve_right hh,hh,hs⟩

theorem jac_axis (hx : R p x = 0) :
    det (form p) x = -p.k*x.2*(T p x+2*p.u*x.2) ∧
      tr (form p) x = -p.k*x.2 + (T p x+2*p.u*x.2) := by
  unfold R at hx
  have hd : p.d = p.k*x.1 := sub_eq_zero.mp hx
  simp [det,tr,T,form,hd]

theorem pair (hk : p.k ≠ 0) (hx : R p x = 0) (hy : R p y = 0)
    (hv : vel (form p) x = 0) (hu : vel (form p) y = 0) (hne : x ≠ y) :
    x.1=y.1 ∧ T p x = -p.u*(x.2+y.2) ∧ x.1*(x.1-1)=p.u*x.2*y.2 := by
  have he : x.1 = y.1 := mul_left_cancel₀ hk ((sub_eq_zero.mp hx).symm.trans (sub_eq_zero.mp hy))
  have hn : x.2 ≠ y.2 := fun h => hne (Prod.ext he h)
  have ha := congrArg Prod.snd ((motion p x).symm.trans hv)
  have hb := congrArg Prod.snd ((motion p y).symm.trans hu)
  change x.1*(x.1-1)+T p x*x.2+p.u*x.2^2=0 at ha
  change y.1*(y.1-1)+T p y*y.2+p.u*y.2^2=0 at hb
  rw [show T p y=T p x by unfold T; rw [he],←he] at hb
  have hh : (x.2-y.2)*(T p x+p.u*(x.2+y.2))=0 := by linear_combination ha-hb
  have hl := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨he,by linarith,?_⟩
  linear_combination ha-x.2*hl

theorem neq (hx : x ∈ Zeros.saddles f) (hy : y ∈ Zeros.sources f) : x ≠ y :=
  fun e => (e ▸ hx.2).not_gt hy.2.1

theorem blocked (h₀ : 0 ∈ Zeros.sources (form p)) (h₁ : (1,0) ∈ Zeros.sources (form p))
    (hx : x ∈ Zeros.saddles (form p)) (hy : y ∈ Zeros.saddles (form p)) (hne : x ≠ y) : Blocked p := by
  have hd := (at_zero p).1 ▸ h₀.2.1
  have hh := (at_zero p).2 ▸ h₀.2.2
  have hk := sub_pos.mp ((at_one p).1 ▸ h₁.2.1)
  have hk' := hd.trans hk
  have ha := (axis hx.1 (neq hx h₀) (neq hx h₁)).1
  have hb := (axis hy.1 (neq hy h₀) (neq hy h₁)).1
  obtain ⟨he,ht,_⟩ := pair hk'.ne' ha hb hx.1 hy.1 hne
  have hd' : det (form p) x + det (form p) y = -p.k * (p.u*(x.2-y.2)^2) := by
    rw [(jac_axis ha).1,(jac_axis hb).1,show T p y=T p x by unfold T; rw [he],ht]
    ring
  have hpos := pos_of_mul_neg_right (hd' ▸ add_neg hx.2 hy.2) (neg_nonpos.mpr hk'.le)
  exact ⟨hd,hk'.ne',hh,(pos_of_mul_pos_left hpos (sq_nonneg _)).le,.inr ⟨hk,(at_one p).2 ▸ h₁.2.2⟩⟩

theorem angular_ne (hc : CW f 0) (ho : occupied f 0)
    (h₀ : 0 ∈ Zeros.sources f) (h₁ : v ∈ Zeros.sources f) (hn : v ≠ 0)
    (hx : x ∈ Zeros.saddles f) (hy : y ∈ Zeros.saddles f) (hne : x ≠ y) :
    ang f (act (jac f 0) v) ≠ 0 := by
  intro he
  obtain ⟨M,p,h,hm,_⟩ := secant_form hc hn h₀.1 h₁.1 he
  have h' := blocked (act_zero M ▸ source_push h h₀) (hm ▸ source_push h h₁)
    (saddle_push h hx) (saddle_push h hy) ((inject h).ne hne)
  exact h'.vacant (occupied_push h ho)

end Chambers.Wall
