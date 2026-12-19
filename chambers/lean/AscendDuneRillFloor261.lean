import AscendDuneRillDual261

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

open Boom (Floor)
theorem Pin.outer (h:Pin f p m x):∃R,Dock p m R:=
  Boom.dock ⟨h.good,h.safe,h.edge.zero,h.edge.pos⟩ h.toSound.top
    (enclosed_good h.edge.surrounds h.edge.zero) h.hot.le h.touch ⟨_,.inr h.edge⟩

theorem Pin.floor (h:Pin f p m x) (hs:Duets.Stem p m y) (hy:0<y):0≤Δ p m y:=by
  by_contra! hn
  obtain ⟨R,hR⟩:=h.outer
  rcases lt_trichotomy y x with hh|rfl|hh
  · obtain ⟨r,hr,hS⟩:=((show ∀ᶠr in 𝓝[>] (0:ℝ),r∈Ioo 0 y from Ioo_mem_nhdsGT hy).and
      ((source_sign hR.good h.hot).filter_mono nhdsWithin_le_nhds)).exists
    have hv:=hS (hs _ ⟨hr.1,hr.2.le⟩)
    obtain ⟨u,hu,he⟩:=intermediate_value_Icc' hr.2.le (Duets.span_cont h.edge.zero (hs.part hr.1)) ⟨hn.le,hv.le⟩
    exact (hu.2.trans_lt hh).ne (h.only ⟨h.edge.zero,h.edge.pos,hs _ ⟨hr.1.trans_le hu.1,hu.2⟩,sub_eq_zero.mp he⟩)
  · exact hn.ne (sub_eq_zero.mpr h.edge.fix)
  rcases le_total y R with hu|hu
  · obtain ⟨u,hu,he⟩:=intermediate_value_Icc hu (Duets.span_cont h.edge.zero (hR.stem.part hy)) ⟨hn.le,hR.posD.le⟩
    exact (hh.trans_le hu.1).ne' (h.only ⟨h.edge.zero,h.edge.pos,hR.stem _ ⟨hy.trans_le hu.1,hu.2⟩,sub_eq_zero.mp he⟩)
  obtain ⟨u,hu,he⟩:=intermediate_value_Icc' hu (Duets.span_cont h.edge.zero (hs.part hR.length)) ⟨hn.le,hR.posD.le⟩
  exact ((hR.free x h.edge).trans_le hu.1).ne' (h.only ⟨h.edge.zero,h.edge.pos,hs _ ⟨hR.length.trans_le hu.1,hu.2⟩,sub_eq_zero.mp he⟩)
abbrev Row:=Shelf.Site×ℝ
variable {u:Row}

def pt (p:Params) (x:ℝ):Row:=(codeP p,x)
def land (f:Coeff):Set Row:={w|∃m,Pin f (param w.1) m w.2}
def bud (f:Coeff) (p:Params) (x:ℝ):=pt p x∈closure (land f)
theorem grow (j:Pin f p m x):pt p x∈land f:=by
  exact ⟨m,by simpa [pt] using j⟩
theorem bud.touch (h:bud f p x):Touch 2 false f (codeP p):=by
  apply closure_minimal (s:=land f) (t:=Prod.fst ⁻¹' {v|Touch 2 false f v}) ?_
    ((touch_closed 2 false f).preimage continuous_fst) h
  rintro u ⟨m,hh⟩;simpa using hh.touch
theorem bud.radius (h:bud f p x):0≤x:=by
  apply closure_minimal (s:=land f) (t:=Prod.snd ⁻¹' Ici 0) ?_ (isClosed_Ici.preimage continuous_snd) h
  rintro u ⟨m,hh⟩;exact hh.edge.ray.pos.le
theorem bud.cusp (h:bud f p x) (hg:Good p) (he:p.field.eval m=0) (hy:0<m.2)
    (hr:p.field.trace m=0 ∨ 0<x):Floor p m:=by
  intro y hp hs
  by_contra! hn
  obtain ⟨a⟩:=scene hg.toSun hy he ((determinant ..).trans_gt (hg.pure _ ((evalu ..).symm.trans he)))
  have hy:0<(a.mark (codeP p)).2:=by simpa [a.point]
  have hg:Good (param (codeP p)):=by simpa
  have he:(param (codeP p)).field.eval (a.mark (codeP p))=0:=by simpa [a.point]
  have hs:Duets.Stem (param (codeP p)) (a.mark (codeP p)) y:=by simpa [a.point]
  have hn:Δ (param (codeP p)) (a.mark (codeP p)) y<0:=by simpa [a.point]
  have hv:=Shelf.fixed_ray hg.left a.smooth (hs y ⟨hp,le_rfl⟩) he
  have hd:∀ᶠu in 𝓝 (pt p x),∀m,Pin f (param u.1) m u.2 →
      m=a.mark u.1 ∧ Δ (param u.1) m y<0:=by
    filter_upwards [continuousAt_fst.eventually a.solved,continuousAt_fst.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)),
      continuousAt_fst.eventually (hv.eventually_mem (Iio_mem_nhds hn))] with u he hy hv m hm
    have hG:=hm.good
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

end Stream.Rill
end Chambers.Ascend.Dune
