import AscendDuneRillFlow261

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

variable {d:Base} {i:Plane} {B:ℝ}
theorem tip_plus (h:Sun p) (hy:p.q*p.A<(1+p.q)*y) (hx:y<p.A):0<tip p y:=by
  have hq:=h.left
  have ha:=h.pos
  have hk:=sub_pos.mpr h.right
  have hpos:=sub_pos.mpr hx
  have hv:=pos_of_mul_pos_right ((mul_pos hq ha).trans hy) (add_pos zero_lt_one hq).le
  have hu:0<(1-2*p.q)*p.A+2*p.q*y:=by
    apply pos_of_mul_pos_right (a:=1+p.q) _ (by positivity)
    linarith only [mul_pos hk ha,mul_lt_mul_of_pos_left hy hq]
  unfold tip;positivity
theorem tip_minus (h:Sun p) (hy:y<0):y/p.A^2≤tip p y:=by
  have ha:=h.pos
  have hq:=h.left
  have hw:=sub_pos.mpr (hy.trans ha)
  unfold tip
  rw [div_le_div_iff₀ (sq_pos_of_pos ha) (mul_pos ha (sq_pos_of_pos hw))]
  have hh:(1-2*p.q)*p.A+2*p.q*y≤p.A:=by linarith only [mul_pos hq hw]
  have he:p.A^2≤(p.A-y)^2:=by nlinarith only [ha,hy,sq_nonneg y,mul_neg_of_pos_of_neg ha hy]
  linarith only [mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hh (sq_nonneg p.A)) hy.le,
    mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left he ha.le) hy.le]
theorem Rule.low (h:Rule p i B) (w:Narrow p):0<floor p i (-1):=by
  by_contra! hn
  have hr: -1<p.A:=by linarith only [w.pos]
  have hu: -1<(-1:ℝ):=((h.squeeze w ⟨le_rfl,hr⟩ hn).1.range w.toSun w.turn).1
  exact hu.false
theorem Rule.high (h:Rule p i B) (w:Narrow p) (hg:1≤p.A):P p p.A+weight i p.A<total p:=by
  have hr:P p p.A≤0:=le_of_not_gt fun hh=>hg.not_gt (threat w.toSun w.turn w.pos hh).1
  unfold total
  linarith only [hr,min_weight h.pos.le h.span p.A,w.margin,h.slope,w.turn]
def covered (p:Params) (i:Plane) (s:ℝ):=∀y∈Ico (-1:ℝ) p.A,floor p i y=0→s*y≤H p*tip p y
theorem Rule.favor (h:Rule p i B) (w:Narrow p) (g:Guard p i) (ht:0≤t) (hs:covered p i s)
    (he:0<H p ∨ (1≤p.A∧0≤H p∧0≤(wind p s t).2.2)):Favor p i (wind p s t):=by
  refine ⟨he.imp id (fun hh=>⟨hh.2.1,hh.2.2,h.high w hh.1⟩),h.low w,?_⟩
  intro y hy hF
  obtain ⟨hr,_,_⟩:=h.squeeze w hy hF.le
  obtain ⟨hy',hn,_⟩:=hr.range w.toSun w.turn
  rw [reaction w.toSun g ⟨hy',hy.2⟩ hn hF]
  have hv:0<2*i.2*y^2*(1+y)-p.k*(1+p.A)+y:=by linarith only [h.step _ hr]
  linarith only [hs _ hy hF,ht,mul_pos (div_pos hv (add_pos zero_lt_one w.pos)) (mass h.pos y)]
theorem Rule.weak (h:Rule p i B) (w:Narrow p) (he:H p=0) (ha:1≤p.A) (hs:0≤s):covered p i s:=by
  intro y hy hv
  rcases obstruction h w hy hv.le with hh|hh
  · rw [he,zero_mul];exact mul_nonpos_of_nonneg_of_nonpos hs hh.1.le
  exact (ha.not_gt hh.1).elim
theorem Rule.strong (h:Rule p i B) (w:Narrow p) (he:0<H p):∃s,0≤s∧covered p i s∧(s=0∨(hi p<0∧total p<B)):=by
  by_cases hn:∃y∈Ico (-1:ℝ) p.A,floor p i y=0∧y<0
  · obtain ⟨y,hy,hw,hv⟩:=hn
    have hr:hi p<0:=by
      rcases obstruction h w hy hw.le with h|h
      · exact h.2
      exact ((mul_pos w.left w.pos).trans h.2).not_ge (mul_neg_of_pos_of_neg (add_pos zero_lt_one w.left) hv).le |>.elim
    have ha:=w.pos
    refine ⟨H p/p.A^2,by positivity,?_,.inr ⟨hr,(h.squeeze w hy hw.le).2.1⟩⟩
    intro z hz he'
    rcases obstruction h w hz he'.le with hh|hh
    · rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (tip_minus w.toSun hh.1) he.le
    exact (hr.not_ge (Stream.tight w.toSun hh.1.le)).elim
  refine ⟨0,le_rfl,?_,.inl rfl⟩
  intro y hy hv;rw [zero_mul]
  rcases obstruction h w hy hv.le with hh|hh
  · exact (hn ⟨y,hy,hv,hh.1⟩).elim
  exact (mul_pos he (tip_plus w.toSun hh.2 hy.2)).le

end Stream.Rill
end Chambers.Ascend.Dune
