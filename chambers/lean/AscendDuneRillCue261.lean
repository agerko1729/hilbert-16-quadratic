import AscendDuneRillNearer261
import AscendDuneRillFavor261
import AscendDuneRillWeak261
import AscendDuneRillPress261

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

variable {u:Base} {i:Plane} {B:ℝ}
structure Cue (p:Params) (i:Plane) (B:ℝ) (d:Base):Prop extends Favor p i d where
  along:d.1=swing p
  better:d.2.1<0∨(hi p<0∧total p<B)
theorem Cue.goes {d:Base} (h:Cue p i B d) (w:Sun p) (g:Guard p i) (hb:total p≤B):
    ∀ᶠt in 𝓝[>] (0:ℝ),Rill.better p B (line p d t)∧Guard (body p (line p d t)) i:=by
  filter_upwards [improved w h.along hb h.better,
    (h.toFavor.again w g).filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht hu hv
  exact ⟨ht,hu hv.le⟩
theorem Cue.retain {d:Base} (h:Cue p i B d) (w:Sun p):
    0<(codeP p).2.2.2∨0≤(crosswind p d).2.2.2:=by
  rcases h.anchor with hh|hh
  · exact .inl ((height_eq w.range).symm.trans_gt hh)
  exact .inr hh.2.1
theorem strong (w:Narrow p) (r:Rule p i B) (g:Guard p i) (hp:0<H p):
    ∃s,0≤s∧Cue p i B (wind p s 0):=by
  obtain ⟨s,hs,hp',hh⟩:=r.strong w hp
  refine ⟨s,hs,r.favor w g le_rfl hp' (.inl hp),rfl,?_⟩
  rcases hh with rfl|hh
  · exact .inl (by simpa [wind] using drift_neg w)
  exact .inr hh
theorem cold (w:Narrow p) (r:Rule p i B) (g:Guard p i)
    (hp:H p=0) (ha:1≤p.A) (hs:0<Ascend.score p):
    ∃s,0<s∧Cue p i B (wind p s 0):=by
  have hα:p.α=0:=by rw [Params.α,show p.R p.A=0 from hp];simp
  have he:total p=p.β:=by simp [total,hα]
  have hA:=w.pos
  let s:=Ascend.score p/(p.A*(1+p.A))
  have hn:0<s:=by unfold s;positivity
  have hh:(wind p s 0).2.2=0:=by
    unfold wind climb
    rw [he,hp,show tilt p p.β=Ascend.score p from rfl];unfold s
    dsimp;field_simp;ring
  refine ⟨s,hn,r.favor w g le_rfl (r.weak w hp ha hn.le) (.inr ⟨ha,hp.ge,hh.ge⟩),rfl,.inl ?_⟩
  have hv:(wind p s 0).2.1=p.k*(p.θ-total p)/p.A:=by
    unfold wind drift
    rw [he];unfold s Ascend.score
    dsimp;field_simp;unfold Params.k;ring
  rw [hv]
  have hd:p.θ<total p:=by unfold total;linarith only [mul_pos w.turn w.pos,w.margin]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg w.toSun.k_pos (sub_neg.mpr hd)) hA
theorem regular (h:Good p) (w:Narrow p) (r:Rule p i B) (g:Guard p i) (hx:Cross p m x)
    (hd:deriv (Δ p m) x=0) (hf:Boom.Floor p m):
    ∃s,Cue p i B (wind p s 0) ∧ Outer p m x ∧
      ∀a:Scene p m, fderiv ℝ a.gap (pt p x) (crosswind p (wind p s 0),0)<0:=by
  rcases w.trace.eq_or_lt with he|he
  · let k:=h.rest he
    have hz:m=vertex p:=h.toSun.upper_eq h.pure k.pos k.zero hx.pos hx.zero
    subst m
    obtain ⟨hs,hh⟩:=weak_beat k w.turn hx hf hd
    obtain ⟨s,ht,hu⟩:=cold w r g k.flat hh hs
    have hv:0<Chambers.Hopf.first (model p) (vertex p):=
      pos_of_mul_pos_right (k.first.trans_gt (mul_pos h.pos hs)) (pow_nonneg k.freq_pos.le _)
    exact ⟨s,hu,outer hx hf (.inr ⟨k.weak,hv⟩),fun a=>decrease a h.toSun hx hd k.flat.ge ht.le (.inr ht)⟩
  have ht:0<H p:=by unfold H;rw [start h.toSun];exact mul_pos (neg_pos.mpr he) (add_pos zero_lt_one h.pos)
  have hT:0<p.field.trace m:=h.heat (b:=false) hx.pos hx.zero ht
  obtain ⟨s,hs,hv⟩:=strong w r g ht
  exact ⟨s,hv,outer hx hf (.inl hT),fun a=>decrease a h.toSun hx hd ht.le hs (.inl ht)⟩

end Stream.Rill
end Chambers.Ascend.Dune
