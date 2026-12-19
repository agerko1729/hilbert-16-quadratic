import AscendDunePlateauContinue261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open FourCycles.Variation (κ b₀ lam)
open Bautin.Sky (off res)
abbrev Test:=Shelf.Site×ℝ×Base
def force (w:Test):=w.2.1/scale (param w.1)
def charge (w:Test):=(scale (param w.1))⁻¹ • w.2.2
def impelling (w:Test):=Mesa.kick (param w.1) (-1) (force w)
def shear (w:Test):=(charge w).2.1-(impelling w).2.1+force w*off (param w.1)/1000
def bias (w:Test):=(charge w).2.2-(impelling w).2.2+force w*(param w.1).q*Bautin.Sky.dip (param w.1)/1000
structure Permit (w:Test):Prop extends Good (param w.1) where
  toRange:Mesa.Range (param w.1)
  theta:0<(param w.1).θ
  edge:0<ledge (param w.1) (param w.1).A
  neg:force w<0
  a:shear w<0
  b:bias w<0
theorem Permit.forward {w:Test} (h:Permit w):0<scale (param w.1):=div_pos (add_pos zero_lt_one h.pos) h.edge
theorem Permit.push {w:Test} (h:Permit w) (hv:w.2.2.1=1):Mesa.Push (param w.1) (force w) (charge w):=by
  refine ⟨h.toRange,h.neg,?_,?_,?_⟩
  · apply mul_left_cancel₀ h.forward.ne'
    change scale (param w.1)*((scale (param w.1))⁻¹*w.2.2.1)=_
    rw [←mul_assoc,mul_inv_cancel₀ h.forward.ne',one_mul,hv,speed_eq h.toSun h.edge]
  · have hh:=h.a;unfold shear impelling at hh;linarith only [hh]
  have hh:=h.b;unfold bias impelling at hh;linarith only [hh]
theorem Head.permit (h:Head p) (w:Good p) (ht:0<p.θ) (ha:a<0):
    Permit (codeP p,a,scale p • Mesa.kick p (-1) (a/scale p)):=by
  let z:Test:=(codeP p,a,scale p • Mesa.kick p (-1) (a/scale p))
  have hk:force z=a/scale p:=by simp [force,z]
  have hu:charge z=Mesa.kick p (-1) (a/scale p):=by simp [charge,z,h.forward.ne']
  have hi:impelling z=charge z:=by rw [impelling,hk,hu];simp [z]
  let j:=Mesa.range₀ (w.rest h.zero) h.high h.tall
  have hn:force z<0:=hk.trans_lt (div_neg_of_neg_of_pos ha h.forward)
  change Permit z
  have hz:param z.1=p:=Shelf.recover p
  refine ⟨hz.symm ▸ w,hz.symm ▸ j,by rwa [hz],by rw [hz];exact h.step,hn,?_,?_⟩
  · rw [shear,hi,hz,sub_self,zero_add];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (Mesa.bench j)) (by norm_num)
  rw [bias,hi,hz,sub_self,zero_add]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn h.left) (Mesa.south w.toSun)) (by norm_num)

set_option maxHeartbeats 1200000 in
theorem Permit.near {w:Test} (h:Permit w):∀ᶠu in 𝓝 w,Permit u:=by
  have hq:0<w.1.1.1:=h.left
  have hk:0<1-w.1.1.1:=h.toSun.k_pos
  have ha:0<w.1.2.1:=h.pos
  have ho:ContinuousAt (fun v:Test=>off (param v.1)) w:=by
    simp only [off,Shelf.form];fun_prop (disch:=positivity)
  have hd:ContinuousAt (fun v:Test=>Bautin.Sky.dip (param v.1)) w:=by
    simp only [Bautin.Sky.dip,Bautin.Sky.g,Shelf.form];fun_prop (disch:=positivity)
  have hr:ContinuousAt (fun v:Test=>res (param v.1) 0 0) w:=by
    simp only [res,Params.k,off,Bautin.Sky.dip,Bautin.Sky.g,Shelf.form];fun_prop (disch:=positivity)
  have he:ContinuousAt (fun v:Test=>ledge (param v.1) (param v.1).A) w:=by
    unfold ledge Params.k Shelf.form;fun_prop
  have ht:ContinuousAt (fun v:Test=>(param v.1).θ) w:=by
    unfold Params.θ Params.k Shelf.form;fun_prop (disch:=positivity)
  have hA:ContinuousAt (fun v:Test=>(param v.1).A) w:=continuousAt_fst.snd.fst
  have hQ:ContinuousAt (fun v:Test=>(param v.1).q) w:=continuousAt_fst.fst.fst
  have hs:ContinuousAt (fun v:Test=>scale (param v.1)) w:=(continuousAt_const.add hA).div he h.edge.ne'
  have hv:ContinuousAt force w:=continuousAt_snd.fst.div hs h.forward.ne'
  have hP:ContinuousAt charge w:=(hs.inv₀ h.forward.ne').smul continuousAt_snd.snd
  have hw:ContinuousAt (fun v:Test=>Course.wind (param v.1)) w:=by
    simp only [Course.wind,Bautin.Sky.Press.V,κ,b₀,lam,Params.direction,Params.R,Params.xNull_eq,Params.t,Params.k,Shelf.form]
    fun_prop (disch:=positivity)
  have hi:ContinuousAt impelling w:=by unfold impelling Mesa.kick;fun_prop
  have hS:ContinuousAt shear w:=(hP.snd.fst.sub hi.snd.fst).add ((hv.mul ho).div_const _)
  have hB:ContinuousAt bias w:=(hP.snd.snd.sub hi.snd.snd).add (((hv.mul hQ).mul hd).div_const _)
  filter_upwards [continuousAt_fst.eventually h.toGood.near,hr.eventually_mem (Ioi_mem_nhds h.toRange.power),
    hQ.eventually_mem (Iio_mem_nhds h.toRange.high),hA.eventually_mem (Ioi_mem_nhds h.toRange.large),ht.eventually_mem (Ioi_mem_nhds h.theta),
    he.eventually_mem (Ioi_mem_nhds h.edge),hv.eventually_mem (Iio_mem_nhds h.neg),
    hS.eventually_mem (Iio_mem_nhds h.a),hB.eventually_mem (Iio_mem_nhds h.b)]
    with v hg hr hq ha ht he hv hs hb
  exact ⟨hg,⟨hg.toSun,hr,hq,ha⟩,ht,he,hv,hs,hb⟩
end Plateau

end Chambers.Ascend.Dune
