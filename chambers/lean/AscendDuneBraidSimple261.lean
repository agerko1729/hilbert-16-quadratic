import AscendDuneBraidBeat261
import AscendBasinDecline261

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

namespace Braid
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
open Basin (Area)
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

variable {L I R:ℝ}
open Basin (action changes)
theorem Beat.simple (w:Beat p m L I R) (hs:Sun p) (ht:0<p.θ) (hb:0≤p.β)
    (h:Cross p m x) (hu:x∈Ioo L R):deriv (Δ p m) x≠0:=by
  intro hn
  have hp:=(region hs ht hb h w.sink hn.le).mode h w.sink hn.le
  obtain ⟨a,ha,hs,he,_⟩ := branch (p:=p) (v:=base p) hp.range.2.2.2 h.pos h.zero
    (good_det (enclosed_good h.surrounds h.zero))
  let D := gapD p a
  let t := (x,base p)
  obtain ⟨hd,hr,hb,hq⟩ := action hp ha hs h w.sink hn
  obtain ⟨hf,hg⟩ := changes hd hr hb hq
  have h₀ : D t=0 := by simp only [D,t,gapD,original,ha];exact sub_eq_zero.mpr h.fix

  have ht : ∀ᶠ z in 𝓝 t,D z=D t →
      (z.1<I ∧ 0≤Motion.col D rad z) ∨ (I<z.1 ∧ Motion.col D rad z≤0) := by
    filter_upwards [continuousAt_snd.eventually (w.keeps ha hs he),hd.eventually_analyticAt,
      continuousAt_fst.eventually_mem (Ioo_mem_nhds hu.1 hu.2)] with z hw hd hz he
    have hx' : Cross (fit p z.2) (a z.2) z.1 :=
      ⟨hw.zero,hw.pos,hw.ret _ ⟨hz.1.le,hz.2.le⟩,sub_eq_zero.mp (he.trans h₀)⟩
    have hc : deriv (Δ (fit p z.2) (a z.2)) z.1=Motion.col D rad z := radial hd.differentiableAt
    rw [←hc]

    exact hw.locate hx' hz
  rcases w.locate h hu with ⟨hl,_⟩|⟨hl,_⟩
  · have hh:∀ᶠz in 𝓝 t,z.1<I:=continuousAt_fst.eventually_mem (Iio_mem_nhds hl)
    obtain ⟨z,⟨h₁,h₂⟩,he,hs⟩:=(hf.and_eventually (ht.and hh)).exists
    exact h₂.not_ge ((he h₁).resolve_right fun h=>hs.not_ge h.1.le).2
  have hh:∀ᶠz in 𝓝 t,I<z.1:=continuousAt_fst.eventually_mem (Ioi_mem_nhds hl)
  obtain ⟨z,⟨h₁,h₂⟩,he,hs⟩:=(hg.and_eventually (ht.and hh)).exists
  exact h₂.not_ge ((he h₁).resolve_left fun h=>hs.not_ge h.1.le).2

structure Crest (p:Params) (m:Plane) (I R:ℝ):Prop where
  zero:p.field.eval m=0
  pos:0<m.2
  good:m∈p.field.good
  sink:p.field.trace m<0
  low:0<I
  high:I<R
  ret:Duets.Stem p m R
  up:0<Δ p m I
  right:Δ p m R<0
namespace Crest
variable (w:Crest p m I R)
include w
theorem beat (hx:0<x):∃L,L<x∧Beat p m L I R:=by
  obtain ⟨L,hL,h₀⟩:=((show ∀ᶠy in 𝓝[>] (0:ℝ),y∈Ioo 0 (min x I) from Ioo_mem_nhdsGT (lt_min hx w.low)).and
    ((sink_sign ⟨w.good,w.sink⟩).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨h₁,h₂⟩:=lt_min_iff.mp hL.2
  exact ⟨L,h₁,w.zero,w.pos,w.sink,h₂,w.high,w.ret.part hL.1,h₀ (w.ret _ ⟨hL.1,(h₂.trans w.high).le⟩),w.up,w.right⟩
theorem roots:∃u v,Cross p m u∧Cross p m v∧u<I∧I<v∧v<R:=by
  obtain ⟨_,_,b⟩:=w.beat w.low
  obtain ⟨u,hu,v,hv,he,hh⟩:=b.roots
  exact ⟨_,_,he,hh,hu.2,hv⟩
theorem slopes (hs:Sun p) (ht:0<p.θ) (hb:0≤p.β) (h:Cross p m x) (hx:x<R):
    (x<I∧0<deriv (Δ p m) x)∨(I<x∧deriv (Δ p m) x<0):=by
  obtain ⟨L,hL,b⟩:=w.beat h.ray.pos
  have hn:=b.simple hs ht hb h ⟨hL,hx⟩
  rcases b.locate h ⟨hL,hx⟩ with ⟨hi,hd⟩|⟨hi,hd⟩
  · exact .inl ⟨hi,hd.lt_of_ne hn.symm⟩
  exact .inr ⟨hi,hd.lt_of_ne hn⟩
end Crest

end Braid
end Chambers.Ascend.Dune
