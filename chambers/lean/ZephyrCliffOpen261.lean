import ZephyrCoveEnd261
import ZephyrGlenTent261
import AscendDuneBraidLimit261
import AscendDunePlateauPermit261
import SkiesHazelAxis261
import AscendValeSeptic261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}

structure Open (p:Params):Prop extends Good p where
  angle:0<p.θ
  back:p.θ<p.β
  top:p.α<p.A*(p.β-p.θ)
  small:p.q*p.A-p.k<0
theorem at_weak (w:Air p) (ha:Basin.Area p) (hz:Ascend.score p=0):Open p:=by
  refine ⟨w.toGood,w.angle,ha.back,w.level.trans_lt (mul_pos w.pos (sub_pos.mpr ha.back)),?_⟩
  have hp:=mul_pos (mul_pos w.k_pos (sq_pos_of_pos (add_pos zero_lt_one w.pos))) w.angle
  unfold Ascend.score at hz
  exact neg_of_mul_neg_left (by linarith only [hp,hz]) w.away.le
open FourCycles
theorem rear (w:Sun c) (h:Open c) (hα:0≤c.α) : Bautin.Sky.Mismatch c.flipped := by
  apply Basin.Vale.mismatch w.flip.pos w.left w.right
  intro y hy
  obtain ⟨ha,hb⟩:=c.flipped_residues h.pos
  unfold Positive.correction
  rw [ha,hb]
  change -c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y)<0
  have ht:=h.angle
  have hv:=h.pos
  apply neg_of_mul_neg_right (a:=c.A^2) _ (sq_nonneg _)
  have he:c.A^2*(-c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y))=
    -c.A^2*c.θ*y*(1+y)-c.A*(c.α+c.β-c.θ)*(1+y)+c.α*(1+c.A):=by field_simp;ring
  rw [he]

  have hh:0<c.α+c.β-c.θ:=by linarith only [hα,h.back]
  linarith only [show 0<c.A^2*c.θ*y*(1+y) by positivity,show 0<c.A*(c.α+c.β-c.θ)*y by positivity,h.top]



theorem Open.near (h:Open (param v)):∀ᶠu in 𝓝 v,Open (param u):=by
  have ha:0<v.2.1:=h.pos
  have hq:0<v.1.1:=h.left
  have hk:0<1-v.1.1:=h.k_pos
  have hc:ContinuousAt (fun u:ChartZ=>((param u).θ,(param u).α,(param u).β,(param u).q*(param u).A-(param u).k)) v:=by
    simp only [Params.α,Params.β,Params.θ,Params.k,Params.R,Params.xNull_eq,Params.t,Shelf.form]
    fun_prop (disch:=positivity)
  have he:ContinuousAt (fun u:ChartZ=>(param u).A*((param u).β-(param u).θ)) v:=
    continuousAt_snd.fst.mul (hc.snd.snd.fst.sub hc.fst)
  filter_upwards [h.toGood.near,hc.fst.eventually_const_lt h.angle,hc.fst.eventually_lt hc.snd.snd.fst h.back,
    hc.snd.fst.eventually_lt he h.top,hc.snd.snd.snd.eventually_lt_const h.small] with w hw a b c d
  exact ⟨hw,a,b,c,d⟩
theorem Open.alpha (h:Open (param v)) (hv:v.2.2.2≤0):0≤(param v).α:=by
  unfold Params.α;rw [height_eq h.range,Shelf.height_form]
  exact div_nonneg (neg_nonneg.mpr hv) (add_pos zero_lt_one h.pos).le
theorem Open.calm (h:Open p) (ha:0≤p.α) (hn:¬Nonempty (Flight p)):¬circuit (model p):=by
  intro hc
  rcases h.toSun.emits h.pure hc with he|he
  · exact hn he
  exact Wing.impossible he.some h.toSun.flip.range (rear h.toSun h ha)
end Chambers.Ascend.Dune.Zephyr.Cliff