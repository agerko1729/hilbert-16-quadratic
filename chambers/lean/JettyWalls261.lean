import JettyLine261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open Wheel Lift
open Chambers.Affine (wedge)
open Ascend.Basin (Area)
open Ascend.Basin.Turn (central centered)
open FourCycles (Params)
variable {p:Params} {K:Set Plane} {f:Coeff} {m u:Plane}
open FourCycles hiding wedge
open Trident (Sound Y G tilt)
variable {z s:Plane}
theorem back_vel (he:p.field.eval m=0) (z:Plane):vel (central p m) z=p.field.eval (z+m):=by
  rw [←centered he,add_sub_cancel_right,field_eval]
theorem wall (h:Guard (central p m) K) (hm:Sound p m) (hz:z∈closure (Wheel.inner K)):
    0<(z+m).2:=by
  let b:=fun x:Plane=>(x+m).2
  have ho:0<b 0:=by simpa [b] using hm.up
  apply half h b (by unfold b;fun_prop) ho (-1,0) (by norm_num) (by intros;simp [b]) _ z hz
  intro x hx
  change (x+m).2=0 at hx
  rw [back_vel hm.mark,p.field_eval]
  simp only [wedge,hx,mul_zero,zero_add,mul_neg,mul_one,sub_neg_eq_add]
  exact div_pos hm.pos hm.bank
theorem slant (v:Oblique.NegativeFrame p) (hc:0<p.C) (hz:Y p z=0):
    wedge (p.field.eval z) (v.r,1)=G p:=by
  have he:=congrArg Prod.snd (Oblique.raw_velocity p v.r v.root v.det.ne z)
  have h₁: (tilt v z).2=0:=((Trident.names v hc).2.2 z).symm.trans hz
  rw [←Trident.tilt] at he
  simp [Oblique.lin,Trident.negSign,Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval,Oblique.raw,h₁] at he
  rw [(Trident.names v hc).1]
  simp only [wedge,mul_one,FourCycles.Field.eval,FourCycles.Poly.eval]
  linarith only [he]
theorem pocket (h:Guard (central p m) K) (hm:Sound p m) (hf:m∈p.field.good) (hg:0<G p)
    (hz:z∈closure (Wheel.inner K)):0<Y p (z+m):=by
  obtain ⟨v⟩:=Oblique.negative_frame hm.low hm.dn hm.theta
  have hc:=hm.toArea.negative_C hm.dn
  let b:=fun x:Plane=>Y p (x+m)
  have ho:0<b 0:=by
    simp only [b,zero_add,(Trident.names v hc).2.2]
    exact Oblique.ordinate_mark_pos p v.r v.root v.det.ne hf hm.up
  have hline (x:Plane) (t:ℝ):b (x+t • (v.r,1))=b x:=by
    simp [b,Y,Trident.choose_plus v hc];ring
  apply half h b (by unfold b Y;fun_prop) ho (v.r,1) v.positive.ne' hline _ z hz
  intro x hx
  rw [back_vel hm.mark,slant v hc hx];exact hg
end Chambers.Jetty