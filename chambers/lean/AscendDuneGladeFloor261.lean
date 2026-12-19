import AscendDuneGladeBud261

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

open Arch.Arc.Loom (scene Scene ray touch_closed)
open Braid (Ceiling)
theorem Pin.floor (h:Pin f p m x) (hs:Duets.Stem p m y) (hy:0<y):Δ p m y≤0:=by
  by_contra! hn
  have hu {r:ℝ} (hr:0<r) (ht:r<y) (he:Δ p m r<0):x∈Ioo r y:=by
    obtain ⟨z,hz,h₀⟩:=intermediate_value_Icc ht.le (Duets.span_cont h.edge.zero (hs.part hr)) ⟨he.le,hn.le⟩
    have hx:Cross p m z:=⟨h.edge.zero,h.edge.pos,hs _ ⟨hr.trans_le hz.1,hz.2⟩,sub_eq_zero.mp h₀⟩
    have hw:=h.only hx
    subst z
    exact ⟨hz.1.lt_of_ne fun eq=>he.ne (eq.symm ▸ h₀),hz.2.lt_of_ne fun eq=>hn.ne' (eq ▸ h₀)⟩
  have hf:p.field.attractingFocus m:=⟨enclosed_good h.edge.surrounds h.edge.zero,h.cold⟩
  obtain ⟨r,hr,hg⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 y from Ioo_mem_nhdsGT hy).and
    ((sink_sign hf).filter_mono nhdsWithin_le_nhds)).exists
  have hx: x<y:=(hu hr.1 hr.2 (hg (hs _ (Ioo_subset_Ioc_self hr)))).2
  obtain ⟨_,j⟩:=h.toEdge.rail
  have ha:=(h.edge.ray.regular h.edge.zero).1
  have hd:=gap_derivs ha
  change deriv (Δ p m) x=_ ∧ deriv (deriv (Δ p m)) x=_ at hd
  have he:∀ᶠs in 𝓝[>] x,Δ p m s<0:=
    FourCycles.DoubleParams.Deformation.right_negative (ha.sub analyticAt_id)
      (sub_eq_zero.mpr h.edge.fix) h.flat.le
      (fun hz=>hd.2.trans_lt (opposite_neutral j.repr j.sink _ _ h.edge (sub_eq_zero.mp (hd.1.symm.trans hz))))
  obtain ⟨s,hS,he⟩:=((show ∀ᶠs in 𝓝[>] x,s∈Ioo x y from Ioo_mem_nhdsGT hx).and he).exists
  exact hS.1.not_ge (hu (h.edge.ray.pos.trans hS.1) hS.2 he).1.le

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
  obtain ⟨R,hR,hR'⟩:=Duets.longer j.edge
  apply hn.not_ge (j.floor ?_ hp)
  intro v hv
  rcases le_or_gt v s with e|e
  · exact hR' _ ⟨hv.1,(e.trans_lt (hr.trans hR)).le⟩
  exact hb _ ⟨e.le,hv.2⟩


end Glade

end Chambers.Ascend.Dune
