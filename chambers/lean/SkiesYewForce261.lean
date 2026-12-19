import SkiesYewLift261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Yew
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {A B y:ℝ}

open FourCycles
variable {d e:ℝ} {b:ℝ→ℝ}
def pull (p:Params) (d e:ℝ):Point:=Basin.compete p d-(κ p*e) • shear
theorem impulse (hp:Area p) (z:Plane):
    let F:=p.field
    let b:=Variation.B p
    wedge (F.eval z) (Regular.vector p (pull p d e) z)+
      wedge (F.eval z) (F.eval z-Retention.jac F z z)/(1+p.A)+
      (b.dx z*(F.eval z).1+b.dy z*(F.eval z).2-F.trace z*b.eval z)=
        -κ p*(z.2*(1+z.2)-(d+e*z.2)*(F.eval z).2):=by
  have he:=Basin.identity hp d z
  have hg:Regular.vector p (pull p d e) z=Regular.vector p (Basin.compete p d) z-(κ p*e*z.2,0):=by
    ext <;>simp [Regular.vector,pull,shear] <;>ring
  dsimp only;rw [hg]
  dsimp only [wedge,Prod.fst_sub,Prod.snd_sub] at he ⊢
  linear_combination he
def mass (p:Params) (b y:ℝ):=(1+y)/y*(y^2-(y-p.A)*b)
def flow (v:Flight p) (d e b y:ℝ):=(1+2*p.q)*b/y+d+e*y-mass p b y/speed v y
theorem trace_id (hp:0<p.q) (z:Plane):
    z.2*p.field.trace z=(1+2*p.q)*(p.field.eval z).2+(z.2-p.A)*(1+z.2):=by
  simp [Params.field,Field.eval,Field.trace,Poly.eval,Poly.dx,Poly.dy]
  field_simp;ring
theorem action (hp:Area p) (v:Flight p) (z:Plane) (hz:0<z.2) (b:ℝ):
    z.2*(1+z.2)+(flow v d e b z.2-(d+e*z.2))*(p.field.eval z).2-p.field.trace z*b=
      mass p b z.2*(1-(p.field.eval z).2/speed v z.2):=by
  have he:=trace_id v.good.positive z
  have hn:speed v z.2≠0:=(v.run_pos hz).ne'
  unfold flow mass
  field_simp
  linear_combination -b*(speed v z.2)*he
theorem advantage (v:Flight p) (h:Regular m p D u) (hp:Area p) (hk:0<κ p)
    (hu:u.2=base p) (hz:D u=0) (hr:col D rad u=0)
    (hD:∀y,0<y→HasDerivAt b (flow v d e (b y) y) y)
    (hM:∀t∈Icc 0 (m.time u),0<mass p (b (m.run u t).2) (m.run u t).2):
    0<col D (pull p d e) u:=by
  let F:=p.field
  let g:=Variation.B p
  let q:=pull p d e
  let z:=m.run u
  let w:=m.weight p u
  let X:=fun t=>w t*(κ p*b (z t).2-(wedge (F.eval (z t)) (m.column u q t)+
    wedge (F.eval (z t)) (z t)/(1+p.A)+g.eval (z t)))
  have hd(t)(ht:t∈Icc 0 (m.time u)):HasDerivAt X (w t*κ p*mass p (b (z t).2) (z t).2*
      (1-(F.eval (z t)).2/speed v (z t).2)) t:=by
    have dc := h.columnD ht q
    have hs := h.solution ht
    have hw := h.weightD ht
    rw [hu,original] at dc hs hw
    have hh' : HasDerivAt z (Retention.jac F (z t) (z t)+(F.eval (z t)-Retention.jac F (z t) (z t))) t :=
      hs.congr_deriv (by dsimp [F,z];abel)
    have ha := Retention.variation_rate F hs dc
    have hb := (Retention.variation_rate F hs hh').div_const (1+p.A)
    have hh : HasDerivAt (fun t => g.eval (z t)) (g.dx (z t)*(F.eval (z t)).1+g.dy (z t)*(F.eval (z t)).2) t :=
      (Retention.field_rate ⟨g,g⟩ hs).fst
    have hy : HasDerivAt (fun t => (z t).2) (F.eval (z t)).2 t := hs.snd
    have hu:0<(z t).2:=h.upper t ht
    have hy:= (hD _ hu).comp t hy
    apply (hw.fun_mul ((hy.const_mul (κ p)).fun_sub ((ha.fun_add hb).fun_add hh))).congr_deriv
    have he:=impulse (d:=d) (e:=e) hp (z t)
    have hf:=action (d:=d) (e:=e) hp v (z t) hu (b (z t).2)
    dsimp only [w,z,q,F,g,Function.comp_apply] at he hf ⊢
    linear_combination -m.weight p u t*he + m.weight p u t*(κ p)*hf
  have hm:StrictMonoOn X (Icc 0 (m.time u)):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ha:=interior_subset ht
    rw [(hd t ha).deriv]
    exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) hk) (hM _ ha))
      (sub_pos.mpr ((div_lt_one (v.run_pos (h.upper _ ha))).mpr (lift v h hu hz ha)))
  have he:=hm (left_mem_Icc.mpr h.period_pos.le) (right_mem_Icc.mpr h.period_pos.le) h.period_pos
  have h₀:m.run u 0=m.sec u:=h.start.self_of_nhds
  simp only [X,z,w,h.terminal hz q,h.closed hz,Regular.weight_zero,
    weighted_unit h hz hr,h₀,one_mul,hu,original] at he
  have hv:0<col D q u*m.normal p u:=by
    unfold col Maps.normal
    rw [hu,original]
    unfold F wedge at he
    unfold wedge
    dsimp at he ⊢
    linarith only [he]
  exact pos_of_mul_pos_left hv h.orientation.le
end Chambers.Skies.Median.Haven.Yew