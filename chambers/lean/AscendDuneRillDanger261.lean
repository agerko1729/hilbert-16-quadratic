import AscendDuneRillGuard261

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

variable {i:Plane}
def Danger (p:Params) (y:ℝ):=y∈Icc (-1:ℝ) p.A∧y^2*p.θ/2≤Pi p y
theorem Danger.range (h:Danger p y) (w:Sun p) (ht:0<p.θ): -1<y ∧ y≠0 ∧ p.θ/2≤P p y:=by
  have hn:y≠0:=by
    intro he;subst y
    have hu:=h.2
    unfold Pi L at hu
    have hv:=w.left
    have hw:=w.pos
    have ht:0<p.t:=by unfold Params.t;positivity
    linarith only [hu,show 0<p.t^2*p.q*p.A by positivity]
  have hh:=h.2
  rw [Pi_value hn] at hh
  have hu:p.θ/2≤P p y:=(mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hn)).mp (by linarith only [hh])
  refine ⟨lt_of_le_of_ne h.1.1 ?_,hn,hu⟩
  intro he;subst y;unfold P at hu;linarith only [hu,ht]

structure Rule (p:Params) (i:Plane) (B:ℝ):Prop where
  pos:0< i.1
  span:0≤ i.2
  angle:i.1<p.θ/2
  slope:i.1<p.A*p.θ
  bound:∀y,Danger p y→P p y+i.1<B
  step:∀y,Danger p y→p.k*(1+p.A)-y<2*i.2*y^2*(1+y)
variable {B:ℝ}
theorem Rule.squeeze (h:Rule p i B) (w:Narrow p) (hy:y∈Ico (-1:ℝ) p.A)
    (hf:floor p i y≤0):Danger p y∧total p<B∧p.θ<P p y:=by
  have hn:y≠0:=fun he=>(floor_zero w.toSun).not_ge (he ▸ hf)
  rw [floor_value w.toSun hn,force' w.toSun hn] at hf
  have hh:=nonpos_of_mul_nonpos_left hf (sq_pos_of_ne_zero hn)
  have hH:0≤H p:=by unfold H;rw [start w.toSun];exact mul_nonneg (neg_nonneg.mpr w.trace) (add_pos zero_lt_one w.pos).le
  have ha:total p≤P p y+weight i y:=(mul_le_mul_iff_right₀ (sub_pos.mpr hy.2)).mp (by linarith only [hh,hH])
  have hr:total p≤P p y+i.1:=ha.trans (add_le_add_right (min_weight h.pos.le h.span y) _)
  have hP:p.θ<P p y:=by unfold total at hr;linarith only [hr,w.margin,h.slope]
  have he:Danger p y:=by
    refine ⟨Ico_subset_Icc_self hy,?_⟩
    rw [Pi_value hn]
    linarith only [mul_le_mul_of_nonneg_right hP.le (sq_nonneg y),mul_nonneg (sq_nonneg y) w.turn.le]
  exact ⟨he,hr.trans_lt (h.bound _ he),hP⟩
theorem threat (h:Sun p) (ht:0<p.θ) (hy:0<y) (hp:0<P p y):p.A<1∧p.q*p.A<(1+p.q)*y:=by
  have hv:0<Rock.L p y:=pos_of_mul_pos_right hp (add_pos zero_lt_one hy).le
  have he:0<p.t^2*((1+p.q)*(1-p.A)*y-p.q*p.A)/y^2:=by
    unfold Rock.L at hv;linarith only [hv,h.down]
  have ha:0<(1+p.q)*(1-p.A)*y-p.q*p.A:=pos_of_mul_pos_right ((div_pos_iff_of_pos_right (sq_pos_of_pos hy)).mp he) (sq_nonneg _)
  have hh:=mul_pos (add_pos zero_lt_one h.left) hy
  refine ⟨lt_of_not_ge (fun hn=>?_),?_⟩
  · linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hh.le,mul_pos h.left h.pos,ha]
  linarith only [ha,mul_pos h.pos hh]
theorem obstruction (h:Rule p i B) (w:Narrow p) (hy:y∈Ico (-1:ℝ) p.A)
    (hf:floor p i y≤0): (y<0∧hi p<0)∨(p.A<1∧p.q*p.A<(1+p.q)*y):=by
  obtain ⟨hr,_,hv⟩:=h.squeeze w hy hf
  rcases (hr.range w.toSun w.turn).2.1.lt_or_gt with hn|hn
  · refine .inl ⟨hn,lt_of_not_ge fun hh=>?_⟩
    unfold P at hv
    exact hv.not_ge ((mul_le_mul_of_nonneg_left (Stream.rear w.toSun hh hn) (by linarith only [hy.1])).trans
      (mul_le_of_le_one_left w.turn.le (by linarith only [hn])))
  exact .inr (threat w.toSun w.turn hn (w.turn.trans hv))

end Stream.Rill
end Chambers.Ascend.Dune
