import AscendDuneGladeFloor261
import AscendDuneGladeShort261
import AscendDuneGladeProjection261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

open Stream (lo)
open FourCycles.Focus.General in
theorem high (h:Braid.Ceiling p (vertex p)) (w:Focused p) (hz:Chambers.Hopf.first (model p) (vertex p)=0)
    (hs:Focused.strength p<5):False:=by
  have ht:=FlatSheet.focus_trace w
  have hd:D4 (mode (field (model p)) (vertex p))=0:=by simpa [Chambers.Hopf.first] using hz
  have hs:=w.second hz hs
  have:=ht.wpos
  let P:=order ht (F6 _ hd) hs.ne'
  have hP:0<P.c:=mul_pos (by positivity) hs
  obtain ⟨H⟩:=ht.sectionFlow
  obtain ⟨R,hR,hg⟩:=prod_radius (FourCycles.Confinement.Hopf.hasRay H ht)
  obtain ⟨r,hr,h₁⟩:=Chambers.Hopf.stable_test P ht (mul_pos hP (show (0:ℝ)<1 by norm_num)) hR
  have hu:=hg.self_of_nhds
  have hs:Duets.Stem p (vertex p) r:=by
    simp only [FourCycles.Flow.field_coefficients,model_field] at hu
    exact fun y hy=>hu y (by rw [abs_of_pos hy.1];exact hy.2.trans_lt hr.2) w.zero hy.1
  have hv:=h₁.self_of_nhds ((evalu ..).symm.trans w.zero)
  have hv:0<Δ p (vertex p) r:=by simpa [Chambers.Hopf.displacement,model_field] using hv
  exact hv.not_ge (h r hr.1 hs)


structure Summit (p:Params) : Prop extends Good p where
  angle:p.θ<0
  pole:p.α=0
  fair:Ascend.score p=0
  high:5≤Focused.strength p

theorem gate (h:Rest p) (ht:p.θ<0) (hs:Ascend.score p=0):p.k<p.q*p.A:=by
  unfold Ascend.score at hs
  have hu:=mul_neg_of_pos_of_neg (mul_pos h.k_pos (sq_pos_of_pos (add_pos zero_lt_one h.pos))) ht
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith only [hu,hs]) h.away.le)
theorem limit_first (h:Rest p) (hs:Ascend.score p=0):Chambers.Hopf.first (model p) (vertex p)=0:=by
  have ht:=h.first
  rw [hs,mul_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left (pow_pos h.freq_pos _).ne'
theorem bud.summit (h:bud f p 0) (w:BasePoint p m) (hv:p.α=0) (hb:Fence.Two.Below p):Summit p:=by
  obtain ⟨rfl,k⟩:=w.joined hv
  have he:=h.score w hv
  have ha:=gate k w.angle he
  have hg:=w.weak_good hv hb (by unfold lo;linarith only [ha,w.pos])
  have hc:=h.cusp hg k.zero w.pos (.inl k.weak)
  exact ⟨hg,w.angle,hv,he,le_of_not_gt (high hc (w.focus hv) (limit_first k he))⟩
theorem Summit.empty (h:Summit p):∀x,¬Cross p (vertex p) x:=fun _ hx=>
  (score_high (h.toGood.rest h.pole) h.angle (hx.flights h.range) (.inl h.high)).ne' h.fair

end Glade

end Chambers.Ascend.Dune
