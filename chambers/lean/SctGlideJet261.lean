import SctGlide261

/-! Lift the scalar comparison to a smooth planar
    displacement across the saddle with a pole
    allowed only at the weak mark. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Glide
open Chambers.Affine
variable (P : Base) {p : Plane}
def den (p : Plane) := (Q P p)^2+(p.2*I P p)^2+(p.1*I P p)^2
def jet (p : Plane) : Plane :=
  ((J P p*Q P p+p.1*(I P p)^2*poly P p)/den P p,
    p.2*I P p*(J P p+p.1*(p.1*tail P p+P.b*poly P p))/den P p)
theorem den_spec (h : Cut.FieldGap P) (hp : p≠0) : den P p≠0 := by
  intro he
  unfold den at he
  have hz : vel P.W p=0 := by
    rw [force]
    change (-p.2*I P p,Q P p)=(0,0)
    congr 1 <;>nlinarith only [he,sq_nonneg (Q P p),sq_nonneg (p.2*I P p),sq_nonneg (p.1*I P p)]
  have he' := SecWeak.Gap.solve h hp hz
  simp [he',I,Q,T] at he; exact h.1.ne' he

theorem smooth (h : den P p≠0) : ContDiffAt ℝ 1 (jet P) p := by
  unfold jet J den Q I T tail poly at *;fun_prop (disch:=assumption)

theorem jet_id (h : den P p≠0) : wedge (jet P p) (F P p)=J P p := by
  unfold jet F wedge;dsimp only;field_simp;unfold den J Q;ring
theorem peg : jet P (1,0)=0 := by simp [jet,J,poly]

def DF (p r : Plane) : Plane :=
    (-r.2*I P p-p.2*((P.a-1)*r.1-c P*r.2),r.1*T P p+p.1*(-r.1+P.d*r.2)-2*P.b*p.2*r.2)
theorem derivative (p r : Plane) : Lyap.homD P.W (p,1) (r,0)=DF P p r := by
  ext <;> simp [DF,I,T,c,Lyap.homD,Base.W,SecWeak.S] <;> ring
theorem trace (p r b : Plane) : wedge (DF P p r) b+wedge r (DF P p b)=divF P p*wedge r b := by
  unfold DF I T wedge divF K;ring

variable {x : ℝ→Plane} {r : Plane} {q : ℝ}
theorem F_diff (hx : HasDerivAt x r q) : HasDerivAt (F P ∘ x) (DF P (x q) r) q := by
  have h₁ : HasDerivAt (fun z=>(x z).1) r.1 q:=hx.fst
  have h₂ : HasDerivAt (fun z=>(x z).2) r.2 q:=hx.snd
  have hi:=((h₁.const_mul (P.a-1)).const_add 1).sub (h₂.const_mul (c P))
  have ht:=(h₁.const_sub 1).add (h₂.const_mul P.d)
  apply ((h₂.neg.mul hi).prodMk ((h₁.mul ht).sub ((h₂.pow 2).const_mul P.b))).congr_deriv
  simp [DF,I,T];constructor <;>ring
theorem J_diff (hx : HasDerivAt x r q) : HasDerivAt (J P ∘ x) (DJ P (x q) r) q := by
  have h₁ : HasDerivAt (fun z=>(x z).1) r.1 q:=hx.fst
  have h₂ : HasDerivAt (fun z=>(x z).2) r.2 q:=hx.snd
  have ht:=(h₁.const_sub 1).add (h₂.const_mul P.d)
  have hp:=(((h₁.const_mul (K P+2)).const_add 1).const_mul (s P)).mul (h₁.const_sub 1)
  have hu:=((h₁.const_mul (m P)).const_add (s P*g P)).add (h₂.const_mul (n P))
  apply ((hp.mul ht).add (hu.mul (h₂.pow 2))).congr_deriv
  simp [DJ,T,tail,poly];ring

theorem djet (h : den P p≠0) (hs : H P≠0) :
    wedge (Cut.reaction P (jet P) (Cut.stage (E P)) p) (vel P.W p)=main P p := by
  let x:=Flux.ray p (F P p)
  have hx : x 0=p:=by simp [x,Flux.ray]
  have hp : HasDerivAt x (F P p) 0 := Flux.ray_deriv ..
  have hd := ((smooth P h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hx.symm
  have hc : Continuous (den P) := by unfold den Q I T;fun_prop
  have he : (fun z=>wedge (jet P (x z)) (F P (x z))) =ᶠ[𝓝 0] J P ∘ x := by
    filter_upwards [(hc.continuousAt.comp hp.continuousAt).eventually_ne (show den P (x 0)≠0 by rwa [hx])] with z hz
    exact jet_id P hz
  have hq:= (Flux.wedge_rate hd (F_diff P hp)).unique ((J_diff P hp).congr_of_eventuallyEq he)
  simp only [comp_apply,hx] at hq
  have hr:= trace P p (jet P p) (F P p)
  rw [jet_id P h] at hr
  rw [Cut.stage_reaction,force,rate,derivative,←identity P p hs]
  unfold wedge FourCycles.wedge at *
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  linear_combination hq-hr

end Chambers.Sct.Glide
