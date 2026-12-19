import SkiesJuniperRoom261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Juniper
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}


open Holly (Span)
open Yew (scalar speed pole flow integral integralD factor regular poleD split boost linear Gauge Room)
open Cypress (Fails)
variable {v:Flight p} {s:ℝ} {b:ℝ→ℝ}

open Bautin.Sky (off)
theorem identity (hp:Span p) (H : ℝ) (z : Plane) :
    let F := p.field
    let b := Variation.B p
    wedge (F.eval z) (Regular.vector p (compete p H) z)+
      wedge (F.eval z) (F.eval z-Retention.jac F z z)/(1+p.A)+
      (b.dx z*(F.eval z).1+b.dy z*(F.eval z).2-F.trace z*b.eval z)=
        -κ p*(z.2*(1+z.2)-H*(F.eval z).2) := by
  let Y := Variation.Y p z
  let F := p.field
  have hD := Variation.determinant p hp.pos.ne' hp.bank.ne' z
  have he : Regular.vector p (compete p H) z=Y-(b₀ p+κ p*H,0)+
      (1/(1+p.A)) • (Retention.jac F z z-(2:ℝ) • F.eval z) := by
    have ha := hp.pos
    have hq := hp.bank
    ext <;> simp [Y,Regular.vector,compete,Joint.pure,bias,Params.direction,Params.k,Params.t,
      Variation.Y,F,Retention.jac,Params.field,Field.eval,Poly.eval,Poly.dx,Poly.dy] <;> field_simp <;> ring
  dsimp only
  rw [he]
  unfold Y F wedge κ
  dsimp
  linear_combination -hD

theorem impulse (hp:Span p) (z:Plane):
    let F:=p.field
    let b:=Variation.B p
    wedge (F.eval z) (Regular.vector p (pull p d e) z)+
      wedge (F.eval z) (F.eval z-Retention.jac F z z)/(1+p.A)+
      (b.dx z*(F.eval z).1+b.dy z*(F.eval z).2-F.trace z*b.eval z)=
        -κ p*(z.2*(1+z.2)-(d+e*z.2)*(F.eval z).2):=by
  have he:=identity hp d z
  have hg:Regular.vector p (pull p d e) z=Regular.vector p (Basin.compete p d) z-(κ p*e*z.2,0):=by
    ext <;>simp [Regular.vector,pull,shear] <;>ring
  dsimp only;rw [hg]
  dsimp only [wedge,Prod.fst_sub,Prod.snd_sub] at he ⊢
  linear_combination he
theorem action (hp:Span p) (v:Flight p) (z:Plane) (hz:0<z.2) (b:ℝ):
    z.2*(1+z.2)+(flow v d e b z.2-(d+e*z.2))*(p.field.eval z).2-p.field.trace z*b=
      mass p b z.2*(1-(p.field.eval z).2/Yew.speed v z.2):=by
  have he:=Yew.trace_id v.good.positive z
  have hn:Yew.speed v z.2≠0:=(v.run_pos hz).ne'
  unfold flow mass
  field_simp
  linear_combination -b*(Yew.speed v z.2)*he
theorem lift (v:Flight p) (h:Regular m p D u) (hu:u.2=base p) (hz:(m.run u 0).2=(m.run u (m.time u)).2)
    (ht:t∈Icc 0 (m.time u)):(p.field.eval (m.run u t)).2 < Yew.speed v (m.run u t).2:=by
  let z:=m.run u
  let y:=fun t=>(z t).2
  let X:=v.span∘z
  let c:=fun t=>(1+p.q)*(z t).1+v.term (y t)*y t+(1-p.A+p.q*off p)
  have hzD(t)(ht:t∈Icc 0 (m.time u)):HasDerivAt z (p.field.eval (z t)) t:=by
    have hh:=h.solution ht;rw [hu,original] at hh;exact hh
  have hy(t)(ht:t∈Icc 0 (m.time u)):0<y t:=h.upper t ht
  have hc:ContinuousOn c (Icc 0 (m.time u)):=by
    intro t ht;apply ContinuousAt.continuousWithinAt
    have hd:ContinuousAt z t:=(hzD _ ht).continuousAt
    have he:ContinuousAt y t:=hd.snd
    have hg:ContinuousAt v.term (y t):=by
      have hu:=(v.tangent_rate (hy _ ht)).continuousAt
      have hv:=v.ratioTerm_cont (hy _ ht)
      unfold Flight.term;fun_prop
    unfold c;fun_prop
  have hX(t)(ht:t∈Icc 0 (m.time u)):HasDerivAt X (X t*c t) t:=by
    have hh:=hzD _ ht
    have hd:HasDerivAt y (p.field.eval (z t)).2 t:=hh.snd
    have he:=((v.tangent_rate (hy _ ht)).comp t hd).fun_mul (hd.pow 2)
    have hf:=((hasDerivAt_const t (off p)).fun_sub hh.fst).fun_mul hh.snd
    apply ((he.fun_add hf).sub_const _).congr_deriv
    have hu:=v.cofactor (z t) (hy _ ht)
    rw [←evalu] at hu
    dsimp only [comp_apply,X,c,y,Pi.pow_apply]
    have hj:(z t).2≠0:=(hy _ ht).ne'
    field_simp;linear_combination hu
  have ha:y 0=y (m.time u):=hz
  obtain ⟨r,hr,hr'⟩:=exists_hasDerivAt_eq_zero (f:=y) (f':=fun t=>(p.field.eval (z t)).2) h.period_pos
    (fun t ht=>(hzD t ht).continuousAt.snd.continuousWithinAt) ha (fun t ht=>(hzD t (Ioo_subset_Icc_self ht)).snd)
  have hp:0<X r:=by
    unfold X;rw [comp_apply,v.span_run,←evalu,hr',sub_zero]
    exact v.run_pos (hy _ (Ioo_subset_Icc_self hr))
  have hv:=scalar hc hX (Ioo_subset_Icc_self hr) ht hp
  rw [show X t=v.span (z t) from rfl,v.span_run,←evalu] at hv
  exact sub_pos.mp hv

end Chambers.Skies.Median.Haven.Juniper