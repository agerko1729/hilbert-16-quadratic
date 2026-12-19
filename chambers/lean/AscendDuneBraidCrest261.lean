import AscendDuneBraidOuter261
import AscendDuneBraidSimple261
import AscendDuneRillFlock261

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

open Stream.Rill (Row pt)
def Ceiling (p:Params) (m:Plane):=∀y,0<y→Duets.Stem p m y→Δ p m y≤0
theorem Pin.floor (h:Pin f p m x) (hs:Duets.Stem p m y) (hy:0<y):Δ p m y≤0:=by
  by_contra! hn
  obtain ⟨R,hR⟩:=h.outer
  have hr:y<R:=by
    by_contra! hh
    obtain ⟨u,hu,he⟩:=intermediate_value_Icc hh (Duets.span_cont h.edge.zero (hs.part hR.length)) ⟨hR.negD.le,hn.le⟩
    exact (hR.free u ⟨h.edge.zero,h.edge.pos,hs _ ⟨hR.length.trans_le hu.1,hu.2⟩,sub_eq_zero.mp he⟩).not_ge hu.1
  let C:Crest p m y R:=⟨h.edge.zero,h.edge.pos,hR.good,h.cold,hy,hr,hR.stem,hn,hR.negD⟩
  rcases C.slopes h.toSun h.small.theta h.away.le h.edge (hR.free _ h.edge) with he|he
  · exact he.2.ne' h.flat
  exact he.2.ne h.flat
def land (f:Coeff):Set Row:={w|∃m,Pin f (param w.1) m w.2}
def bud (f:Coeff) (p:Params) (x:ℝ):=pt p x∈closure (land f)
theorem grow (j:Pin f p m x):pt p x∈land f:=by
  exact ⟨m,by simpa [pt] using j⟩
theorem bud.touch (h:bud f p x):Touch 2 true f (codeP p):=by
  apply closure_minimal (s:=land f) (t:=Prod.fst ⁻¹' {v|Touch 2 true f v}) ?_
    ((touch_closed 2 true f).preimage continuous_fst) h
  rintro u ⟨m,hh⟩;simpa using hh.touch
theorem bud.radius (h:bud f p x):0≤x:=by
  apply closure_minimal (s:=land f) (t:=Prod.snd ⁻¹' Ici 0) ?_ (isClosed_Ici.preimage continuous_snd) h
  rintro u ⟨m,hh⟩;exact hh.edge.ray.pos.le
theorem bud.cusp (h:bud f p x) (hg:Good p) (he:p.field.eval m=0) (hy:0<m.2)
    (hr:p.field.trace m=0 ∨ 0<x):Ceiling p m:=by
  intro y hp hs
  by_contra! hn
  obtain ⟨a⟩:=scene hg.toSun hy he ((determinant ..).trans_gt (hg.pure _ ((evalu ..).symm.trans he)))
  have hy:0<(a.mark (codeP p)).2:=by simpa [a.point]
  have hg:Good (param (codeP p)):=by simpa
  have he:(param (codeP p)).field.eval (a.mark (codeP p))=0:=by simpa [a.point]
  have hs:Duets.Stem (param (codeP p)) (a.mark (codeP p)) y:=by simpa [a.point]
  have hn:0<Δ (param (codeP p)) (a.mark (codeP p)) y:=by simpa [a.point]
  have hv:=Shelf.fixed_ray hg.left a.smooth (hs y ⟨hp,le_rfl⟩) he
  have hd:∀ᶠu in 𝓝 (pt p x),∀m,Pin f (param u.1) m u.2 →
      m=a.mark u.1 ∧ 0<Δ (param u.1) m y:=by
    filter_upwards [continuousAt_fst.eventually a.solved,continuousAt_fst.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)),
      continuousAt_fst.eventually (hv.eventually_mem (Ioi_mem_nhds hn))] with u he hy hv m hm
    have hG:=hm.toGood
    have hh:=hG.toSun.upper_eq hG.pure hy he hm.edge.pos hm.edge.zero
    exact ⟨hh,by rwa [hh]⟩
  have hu:∃ᶠu in 𝓝 (pt p x),u∈land f:=mem_closure_iff_frequently.mp h
  rcases hr with ht|hx
  · have ht:(param (codeP p)).field.trace (a.mark (codeP p))=0:=by simpa [a.point]
    obtain ⟨u,⟨m,j⟩,hd,hs⟩:=(hu.and_eventually (hd.and (continuousAt_fst.eventually (weak_stem hg a.smooth he ht hs)))).exists
    obtain ⟨rfl,hn⟩:=hd m j
    exact hn.not_ge (j.floor (hs j.edge.zero) hp)
  obtain ⟨s,hS,hX⟩:=exists_between hx
  have hB:=Shelf.fixed_band hg.left a.smooth (hs.part hS) he
  obtain ⟨u,⟨m,j⟩,hd,hb,hr⟩:=(hu.and_eventually (hd.and ((continuousAt_fst.eventually hB).and
    (continuousAt_snd.eventually_mem (Ioi_mem_nhds hX))))).exists
  obtain ⟨rfl,hn⟩:=hd m j
  obtain ⟨R,hR⟩:=j.outer
  apply hn.not_ge (j.floor ?_ hp)
  intro v hv
  rcases le_or_gt v s with e|e
  · exact hR.stem _ ⟨hv.1,(e.trans_lt (hr.trans (hR.free _ j.edge))).le⟩
  exact hb _ ⟨e.le,hv.2⟩

theorem bud.flat (h:bud f p x) (w:Good p) (hx:Cross p m x):deriv (Δ p m) x=0:=by
  obtain ⟨a⟩:=scene w.toSun hx.pos hx.zero ((determinant ..).trans_gt (w.pure _ ((evalu ..).symm.trans hx.zero)))
  have he:AnalyticAt ℝ a.gap (pt p x):=(a.reg w.toSun hx.ray hx.zero).1
  rw [a.slope_here he]
  by_contra hn
  have ht:=((Motion.col_reg he ray).continuousAt.eventually_ne hn).and he.eventually_analyticAt
  have hv:=continuousAt_fst (p:=pt p x)
  obtain ⟨u,⟨m,j⟩,⟨hy,hz,hg⟩,h₁,h₂⟩:=((mem_closure_iff_frequently.mp h).and_eventually
    ((hv.eventually (Stream.Rill.Scene.visible a w hx.pos)).and ht)).exists
  have hu:=j.flat
  rw [hg.toSun.upper_eq hg.pure hy hz j.edge.pos j.edge.zero,a.slope_eq h₂.differentiableAt] at hu
  exact h₁ hu


end Braid
end Chambers.Ascend.Dune
