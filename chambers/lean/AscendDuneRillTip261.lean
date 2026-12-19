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

variable {i:Plane} {B:ℝ}
def J (p:Params) (u:Base):=(p.q*u.1-p.k)*u.2.1+p.k*(1+u.1)^2*p.θ
def jd' (p:Params) (d:Base):=(p.q*total p+2*p.k*(1+p.A)*p.θ)*d.1+(p.q*p.A-p.k)*d.2.1
theorem J_D (p:Params) (d:Base):HasDerivAt (fun t=>J p (line p d t)) (jd' p d) 0:=by
  have hv (a b:ℝ):HasDerivAt (fun x:ℝ=>a+x*b) b 0:=by simpa using ((hasDerivAt_id' 0).mul_const b).const_add a
  have h:=hv p.A d.1
  have k:=hv (total p) d.2.1
  apply ((((h.const_mul p.q).sub_const p.k).fun_mul k).fun_add ((((h.const_add 1).fun_pow 2).const_mul p.k).mul_const p.θ)).congr_deriv
  unfold jd';ring
theorem apex_rate (h:Sun p) (hz:tilt p (total p)=0) (hw:Focused.strength p=5):
    jd' p (wind p 0 0)=0:=by
  have ha:=h.pos
  have hk:=h.k_pos
  have hv:p.θ=(p.k-p.q*p.A)*total p/(p.k*(1+p.A)^2):=by
    apply (eq_div_iff (by positivity)).mpr;unfold tilt at hz;linarith only [hz]
  have he:jd' p (wind p 0 0)=total p*(5-Focused.strength p)/(1+p.A)^2:=by
    unfold jd' wind swing drift Focused.strength
    dsimp only
    rw [hv];field_simp;unfold Params.k;ring
  rw [he,hw];ring
theorem cusp (w:Narrow p) (r:Rule p i B) (g:Guard p i)
    (hp:H p=0) (hs:Ascend.score p=0) (hw:Focused.strength p=5):
    ∃d,Cue p i B d∧d.2.2=0∧jd' p d<0:=by
  have hα:p.α=0:=by rw [Params.α,show p.R p.A=0 from hp];simp
  have he:total p=p.β:=by simp [total,hα]
  have hz:tilt p (total p)=0:=by rw [he];exact hs
  have hD:=drift_neg w
  have hA:=w.pos
  have hθ:=w.turn
  have hk:=w.toSun.k_pos
  have hB:0<total p:=(mul_pos hθ (add_pos zero_lt_one hA)).trans_le w.margin
  have hq:p.q*p.A-p.k<0:=neg_of_mul_neg_left (by unfold tilt at hz;linarith only [hz,show 0<p.k*(1+p.A)^2*p.θ by positivity]) hB.le
  have ha:1≤p.A:=by unfold Focused.strength at hw;unfold Params.k at hq;linarith only [hw,hq]
  let s:= -drift p (total p)/2
  have hn:0<s:=half_pos (neg_pos.mpr hD)
  let d:=wind p s (p.A*s)
  have hd:d.2.2=0:=by simp [d,wind,climb,hz,hp]
  refine ⟨d,⟨r.favor w g (mul_pos hA hn).le (r.weak w hp ha hn.le) (.inr ⟨ha,hp.ge,hd.ge⟩),rfl,
    .inl (by change drift p (total p)+s<0;unfold s;linarith only [hD])⟩,hd,?_⟩
  have hJ:jd' p d=jd' p (wind p 0 0)+(p.q*p.A-p.k)*s:=by unfold jd' d wind;dsimp;ring
  rw [hJ,apex_rate w.toSun hz hw,zero_add]
  exact mul_neg_of_neg_of_pos hq hn

end Stream.Rill
end Chambers.Ascend.Dune
