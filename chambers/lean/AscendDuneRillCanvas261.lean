import AscendDuneRillWeak261
import AscendDuneRillTransport261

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

variable {a:Scene p m} {d:Shelf.Site}
def Canvas (a:Scene p m) (u:Row):=
  0<(a.mark u.1).2 ∧ (param u.1).field.eval (a.mark u.1)=0 ∧ Good (param u.1) ∧0<(param u.1).θ∧
    (0<u.2→ a.gap u<0→∃R,Ascend.Dip (param u.1) (a.mark u.1) u.2 R)
theorem canvas (a:Scene p m) (h:Good p) (he:p.field.eval m=0) (ht:0<p.θ) (hy:0<m.2)
    (hx:0≤x) (hh:x=0→p.field.trace m=0) (ho:Outer p m x):∀ᶠu in 𝓝 (pt p x),Canvas a u:=by
  obtain ⟨R,hR,hS,hV⟩:=ho
  have hu:Good (param (codeP p)):=by simpa
  have hE:(param (codeP p)).field.eval (a.mark (codeP p))=0:=by simpa [a.point]
  have hT:Duets.Stem (param (codeP p)) (a.mark (codeP p)) R:=by simpa [a.point]
  have hR':0<Δ (param (codeP p)) (a.mark (codeP p)) R:=by simpa [a.point]
  have hθ:ContinuousAt (fun w:Shelf.Site=>(param w).θ) (codeP p):=by
    have hq:0<(codeP p).1.1:=h.left
    have hk:0<1-(codeP p).1.1:=h.toSun.k_pos
    unfold Params.θ Params.k Shelf.form;fun_prop (disch:=positivity)
  have hv:∀ᶠu:Row in 𝓝 (pt p x),0<u.2→Duets.Span (param u.1) (a.mark u.1) u.2 R:=by
    rcases hx.eq_or_lt with he|hx
    · have hz:(param (codeP p)).field.trace (a.mark (codeP p))=0:=by simpa [a.point] using hh he.symm
      filter_upwards [continuousAt_fst.eventually (weak_stem hu a.smooth hE hz hT),continuousAt_fst.eventually a.solved] with u hu hs hv
      exact (hu hs).part hv
    obtain ⟨v,hv,hx⟩:=exists_between hx
    filter_upwards [continuousAt_fst.eventually (Shelf.fixed_band h.left a.smooth (hT.part hv) hE),
      continuousAt_snd.eventually_mem (Ioi_mem_nhds hx)] with u hu hv _ t ht
    exact hu _ ⟨hv.le.trans ht.1,ht.2⟩
  filter_upwards [continuousAt_fst.eventually (Scene.visible a h hy),
    continuousAt_fst.eventually (hθ.eventually_mem (Ioi_mem_nhds (by simpa using ht))),
    continuousAt_fst.eventually ((Shelf.fixed_ray h.left a.smooth (hT R ⟨hx.trans_lt hR,le_rfl⟩) hE).eventually_mem (Ioi_mem_nhds hR')),
    continuousAt_snd.eventually_mem (Iio_mem_nhds hR),hv] with u hu ht hY hR hv
  exact ⟨hu.1,hu.2.1,hu.2.2,ht,fun he hg=>⟨R,hu.2.1,hu.1,hR,hv he,hg,hY⟩⟩
def Tuck (a:Scene p m) (x:ℝ) (d:Shelf.Site):=
  ∀ᶠz:Row×ℝ in 𝓝 (pt p x,0),0<z.2→0<z.1.2→ a.gap z.1=0→ a.gap (shift d z.1 z.2)<0
theorem Tuck.pass (h:Tuck a x d) (hc:∀ᶠu in 𝓝 (pt p x),Canvas a u) (hh:0<(codeP p).2.2.2∨0≤d.2.2.2):Pass f p x d:=by
  have hi:∀ᶠz:Row×ℝ in 𝓝 (pt p x,0),0<z.1.1.2.2.2→0<z.2→0<(shift d z.1 z.2).1.2.2.2:=by
    rcases hh with hh|hh
    · exact ((shift_lim d (pt p x)).eventually
        (continuousAt_fst.snd.snd.snd.eventually_mem (Ioi_mem_nhds hh))).mono fun _ h _ _=>h
    exact Eventually.of_forall fun _ h ht=>add_pos_of_pos_of_nonneg h (mul_nonneg ht.le hh)
  filter_upwards [continuousAt_fst.eventually hc,(shift_lim d (pt p x)).eventually hc,hi,h] with z hU hV hi hD hz ht
  obtain ⟨m,hu,hx⟩:=hz
  have hk:=hU.2.2.1.toSun.upper_eq hU.2.2.1.pure hU.1 hU.2.1 hx.pos hx.zero
  rw [hk] at hx
  let v:=shift d z.1 z.2
  have hpos:0<v.2:=by rw [show v.2=z.1.2 from shift_r ..];exact hx.ray.pos
  obtain ⟨R,hr⟩:=hV.2.2.2.2 hpos (hD ht hx.ray.pos (sub_eq_zero.mpr hx.fix))
  have hH:0<v.1.2.2.2:=hi hu.1.height ht
  have hG:Good (param v.1):=hV.2.2.1
  rw [←Shelf.height_form,←height_eq hG.range] at hH
  exact SignTest.rig ⟨hG,hV.2.2.2.1,hG.heat (b:=false) hr.hy hr.he hH,_,_,hr⟩

end Stream.Rill
end Chambers.Ascend.Dune
