import AscendValeHeadwater261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

namespace Scalar
variable {x y i : ℝ}

variable {z : ℝ→Plane} {v : Plane}

theorem divergence (h : Index p) (hy : 0<v.2) :
    p.field.trace v=(1+2*p.q)*Q p v/v.2+p.h v.2 := by
  rw [Q,←p.divergence _ hy.ne' h.bank.ne']
  simp only [Params.field,FourCycles.Field.trace,FourCycles.Poly.dx,FourCycles.Poly.dy]
  ring

theorem pulse (h : Index p) (hy : 0<v.2) :
    (p.field.eval v).1*v.2+v.1*Q p v=
      (1+p.q)*Q p v^2/v.2+p.h v.2*Q p v+v.2*p.R v.2 := by
  have hb := h.bank
  rw [p.R_expand hy.ne',p.field_eval]
  unfold Q Params.h Params.t
  dsimp only
  field_simp [hb.ne',mul_comm p.q 2];ring

theorem Phi_D (h : Mark p) (hq : 0<p.q)
    (hz : HasDerivAt z (p.field.eval (z s)) s) (hy : 0<(z s).2) :
    HasDerivAt (Phi p ∘ z) (p.field.trace (z s)*Phi p (z s)+T p (z s).2*Q p (z s)) s := by
  have hv : HasDerivAt (fun x=>(z x).2) (p.field.eval (z s)).2 s := hz.snd
  have hx : HasDerivAt (fun x=>(z x).1) (p.field.eval (z s)).1 s := hz.fst
  rw [←Q_eval] at hv
  have hd : HasDerivAt (Q p ∘ z) ((1+p.q)*Q p (z s)^2/(z s).2+p.h (z s).2*Q p (z s)+(z s).2*p.R (z s).2) s := by
    rw [←pulse h.toArea.toIndex hy]
    exact (hx.mul hv).add_const (p.A*p.t)
  have he := ((((hd.pow 2).neg.div hv hy.ne').add
    (((d_D h hq hy).comp s hv).mul hd)).add ((J_D h hq hy).comp s hv))
  rw [divergence h.toArea.toIndex hy]
  convert he using 1 <;> first | rfl | (
    simp only [Function.comp_apply,Pi.neg_apply,Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, Phi,J,←match_speed h hq hy]
    field_simp;ring)

def flow (p : Params) (L : ℝ) (V : ℝ→ℝ) (z : Plane) := -L*Phi p z+V z.2

theorem flow_D (h : Mark p) (hq : 0<p.q) {L : ℝ} {V : ℝ→ℝ}
    (hz : HasDerivAt z (p.field.eval (z s)) s) (hy : 0<(z s).2)
    (he : HasDerivAt V ((1+2*p.q)/(z s).2*V (z s).2+L*T p (z s).2-((z s).2+i)) (z s).2) :
    HasDerivAt (flow p L V ∘ z)
      (p.field.trace (z s)*flow p L V (z s)-((z s).2+i)*Q p (z s)-p.h (z s).2*V (z s).2) s := by
  have hv : HasDerivAt (fun x=>(z x).2) (p.field.eval (z s)).2 s := hz.snd
  have hd := ((Phi_D h hq hz hy).const_mul (-L)).add (he.comp s hv)
  convert hd using 1 <;> first | rfl | (
    simp only [flow,divergence h.toArea.toIndex hy,←Q_eval]
    ring)

end Scalar
end Chambers.Ascend.Basin.Vale
