import AscendDuneSillShield261
import AscendDuneRillCue261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

theorem Gate.danger (g:Gate p i) (w:Sun p) (a:Area p) (r:Data p i B)
    (hy:y∈Icc (-1:ℝ) 0) (hz:floor p i y=0):Danger p y ∧ y<0 ∧ total p<B:=by
  have hv:y<0:=hy.2.lt_of_ne fun he=>(floor_zero w).ne' (he ▸ hz)
  have hp:0<p.A-y:=sub_pos.mpr (hv.trans w.pos)
  have ht:0<total p:=add_pos_of_nonneg_of_pos a.alpha (a.theta.trans a.back)
  have hb:weight i y≤ i.1:=min_weight r.pos.le r.span y
  rw [floor_value w hv.ne,force' w hv.ne,mul_eq_zero] at hz
  have he:=hz.resolve_right (pow_ne_zero 2 hv.ne)
  have hH:=start w
  have hu:total p*(-y)+p.A*p.θ≤(P p y+weight i y)*(p.A-y):=by
    unfold total at he ⊢;unfold H at he
    linarith only [he,hH,a.top w.down]
  have hq:2*p.θ/3*(p.A-y)<p.A*p.θ:=by
    linarith only [mul_pos a.theta (show 0<p.A+2*y by linarith only [a.large,hy.1])]
  have hh:p.θ/2<P p y:=by
    apply (mul_lt_mul_iff_left₀ hp).mp
    linarith only [hu,hq,mul_lt_mul_of_pos_right (hb.trans_lt r.bound) hp,mul_pos ht (neg_pos.mpr hv)]
  have hk:Danger p y:=by
    refine ⟨⟨hy.1,(hv.trans w.pos).le⟩,?_⟩
    rw [Pi_value hv.ne]
    linarith only [mul_le_mul_of_nonneg_right hh.le (sq_nonneg y)]
  refine ⟨hk,hv,lt_trans ?_ (r.wash _ hk).2⟩
  apply (lt_div_iff₀ (neg_pos.mpr hv)).mpr
  linarith only [hu,mul_lt_mul_of_pos_right (hb.trans_lt r.norm) hp,mul_pos a.pos a.theta]
theorem station_rate (h:Sun p) (g:Gate p i) (hy:y∈Ioo (-1:ℝ) 0) (hn:y≠0) (he:floor p i y=0):
    total p-P p y-weight i y= -H p/(p.A-y) ∧
    Rock.K p y= 2*i.2*y*weight i y + H p/(p.A-y)^2:=by
  let F:=fun t=>(p.A-t)*(total p-P p t-weight i t)+H p
  have hh (t:ℝ) (ht:t≠0):floor p i t=F t*t^2:=by rw [floor_value h ht,force' h ht];unfold F;ring
  rw [hh _ hn,mul_eq_zero] at he
  have hv:=he.resolve_right (pow_ne_zero _ hn)
  have hm:IsLocalMin F y:=by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2,continuousAt_id.eventually_ne hn] with t ht hs
    rw [hv]
    have he:=g _ (Ioo_subset_Icc_self ht)
    change t≠0 at hs
    rw [hh t hs] at he
    exact nonneg_of_mul_nonneg_left he (sq_pos_of_ne_zero hs)
  have hd:=(((hasDerivAt_id' y).const_sub p.A).fun_mul (((PD p hn).const_sub (total p)).fun_sub (weightD i y))).add_const (H p)
  have hu:=hd.deriv.symm.trans hm.deriv_eq_zero
  have hA:=sub_pos.mpr (hy.2.trans h.pos)
  have ha:total p-P p y-weight i y= -H p/(p.A-y):=(eq_div_iff hA.ne').mpr (by unfold F at hv;linarith only [hv])
  refine ⟨ha,?_⟩
  rw [ha] at hu
  field_simp at hu ⊢
  linarith only [hu]
theorem reaction (h:Sun p) (g:Gate p i) (hy:y∈Ioo (-1:ℝ) 0) (hn:y≠0) (he:floor p i y=0) (s t:ℝ):
    responseG p i (wind p s t) y=(2*i.2*y^2*(1+y)-p.k*(1+p.A)+y)/(1+p.A)*weight i y+
      H p*tip p y-s*y+t:=by
  obtain ⟨hu,hk⟩:=station_rate h g hy hn he
  have hr:=response h (total p) hn
  rw [hk,show total p-P p y= -H p/(p.A-y)+weight i y from sub_eq_iff_eq_add.mp hu] at hr
  unfold responseG wind climb
  rw [tip_value h (hy.2.trans h.pos),show total p-weight i y-P p y= -H p/(p.A-y) by linarith only [hu]]
  dsimp only
  have hp:=h.pos
  have hv:=sub_pos.mpr (hy.2.trans h.pos)
  field_simp at hr ⊢
  linarith only [hr]


theorem tip_neg (w:Sun p) (a:Area p) (hy:y∈Ioo (-1:ℝ) 0):tip p y<0:=by
  have hq:=w.left
  have hp:=w.pos
  have hz:=sub_pos.mpr (hy.2.trans hp)
  have he:0<1-2*p.q:=by linarith only [a.high]
  have hh:0<(1-2*p.q)*p.A+2*p.q*y:=by
    linarith only [mul_lt_mul_of_pos_left a.large he,mul_lt_mul_of_pos_left hy.1 hq,a.high]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hy.2 hh) (by positivity)
def Favor (p:Params) (i:Plane) (d:Base):=∀y∈Icc (-1:ℝ) 0,floor p i y=0 → 0<responseG p i d y
theorem favor (g:Gate p i) (w:Sun p) (a:Area p) (r:Data p i B) (ht:0<t)
    (hs:s=B*t∨B≤total p):Favor p i (wind p s (-t)):=by
  intro y hy he
  obtain ⟨hd,hv,hm⟩:=g.danger w a r hy he
  have hz:y∈Ioo (-1:ℝ) 0:=⟨(hd.range w a.theta).1,hv⟩
  rw [reaction w g hz hv.ne he,hs.resolve_right hm.not_ge]
  have hh:0<(2*i.2*y^2*(1+y)-p.k*(1+p.A)+y)/(1+p.A):=
    div_pos (by linarith only [r.step _ hd]) (add_pos zero_lt_one w.pos)
  have hn:=mul_nonneg_of_nonpos_of_nonpos (show H p≤0 from a.R_A) (tip_neg w a hz).le
  have hu:1<B*(-y):=(div_lt_iff₀ (neg_pos.mpr hv)).mp (by simpa [abs_of_neg hv] using (r.wash _ hd).1)
  linarith only [mul_pos hh (mass r.pos y),hn,mul_lt_mul_of_pos_right hu ht]

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
