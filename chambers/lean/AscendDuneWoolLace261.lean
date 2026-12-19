import AscendDuneWoolFringe261
import AscendDuneWoolBud261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Wool

open FourCycles
open ChamberFlightRadius (euclid)
theorem any_box (h:Shelf.Frame p) (ht:Ascend.height p (Ascend.base p)=0) (hl:lo p<0):
    ∃b, FullBox p b:=by
  rcases le_or_gt p.q (1/3) with hq|hq
  swap;exact h.box ht hq
  obtain ⟨b,hb,he,hs⟩:=pole_roots h.side ht h.beta
  refine ⟨b,hb,he.ge,hs.symm ▸ h.cut,.inr ⟨hq,?_,?_⟩⟩
  · rw [le_div_iff₀ (add_pos zero_lt_one h.side.left)]
    unfold Dune.Stream.lo at hl;linarith only [hl]
  rw [he,FourCycles.One.index,le_div_iff₀ h.side.left]
  unfold Dune.Stream.lo at hl;linarith only [hl,h.side.pos]

theorem inside (hv:v∈closure (Fringe f)) (h:Shelf.Frame (param v)) (ht:Ascend.height (param v) (Ascend.base (param v))=0)
    (hl:lo (param v)<0):Short (param v):=by
  obtain ⟨z,hz,hs⟩:=mem_closure_iff_seq_limit.mp hv
  let q n:=param (z n)
  let p:=param v
  let m:=vertex p
  let a n:=vertex (q n)
  have hg n:=((hz n).2.2.choose_spec)
  have hi n:∃b,FullBox (q n) b:=pole_box ((hg n).toSun.large (hg n).angle)
    ((height_eq (hg n).range).symm.trans (hg n).toWeak.rest.flat) (hz n).1 (hz n).2.1.le (cut (hg n))
  have hc : ChamberPeriodicLimit.converges (fun n => (q n).field) p.field :=
    (Shelf.smooth (v:=v) h.side.left).continuousAt.tendsto.comp hs
  have hh:Tendsto a atTop (𝓝 m):=(Shelf.vertex_good (v:=v) h.side.left).continuousAt.tendsto.comp hs
  choose G P r hG he hr hT using fun n=>middle (hg n).edge (hg n).flat.ge
  have H : ChamberFlightConvergence.Returns q a G true P r :=
    ⟨fun n=>(hg n).edge.zero,he,hG,hr,Eventually.of_forall hT⟩
  obtain ⟨b,hB⟩:=any_box h ht hl
  rcases ChamberFlightConvergence.sequence H hc hh
    ⟨h.side.pos,h.side.left,h.side.right⟩ (h.focused ht).positive (gap_larger h.side) (h.clear ht) with hu|hu
  · choose B hw using hi
    have ha : p.A≤m.2 := le_rfl
    intro y hy
    rcases lt_or_ge (N p y) 0 with hl|hl
    swap
    · exact hB.short (by linarith [hy.1]) hy.2 hy.1.ne' hl
    have hg : Continuous (fun t : Shelf.Site => N (param t) y) := by simp only [N,Shelf.form];fun_prop
    have hneg : ∀ᶠ n in atTop, N (q n) y<0 := (hg.continuousAt.tendsto.comp hs).eventually (Iio_mem_nhds hl)
    have hp : 0<m.2-y := sub_pos.mpr (hy.2.trans_le ha)
    obtain ⟨n,hn,hyn,hh⟩ := (hneg.and ((hs.snd_nhds.fst_nhds.eventually (Ioi_mem_nhds hy.2)).and
      (hu.2 (m.2-y) hp))).exists
    obtain ⟨z,hz,hzy⟩ := (hw n).reaches (hG n) (hr n) (hT n) ⟨hy.1,hyn⟩ hn
    have hdist : euclid (z-m)<m.2-y := hh z hz
    have hsq := ChamberFlightRadius.euclid_sq (z-m)
    simp only [Prod.snd_sub] at hsq
    have lower : m.2-z.2 ≤ euclid (z-m) := by
      nlinarith only [hsq,sq_nonneg (z-m).1,ChamberFlightRadius.euclid_nonneg (z-m)]
    linarith only [lower,hzy,hdist]
  obtain ⟨_,_,_,_,L,_,J,_⟩ := hu
  obtain ⟨Q,z,hQ⟩ := J.returns
  exact fun _ hy=>hB.projection J.upper hQ (J.physical hQ).2 (h.at_vertex ht) le_rfl J.enclosed hy

theorem fringe_good (h:v∈closure (Fringe f)) (hp:Sun (param v)) (hv:(param v).θ<0)
    (hu:(param v).A≤port (param v)):Good (param v):=by
  obtain ⟨hs,ht⟩:=frame h hp hv
  let p:=param v
  have he:p.α=0:=pole_of hs.side ht
  have hw:0≤hi p:=(room_id hp p.A).trans_ge (mul_nonneg hp.k_pos.le (sub_nonneg.mpr hu))
  let hl:Channel.Lane p:=⟨hp,hv,he.le,hs.beta⟩
  apply hl.bay _ (hl.rear hw)
  rcases le_or_gt 0 (lo p) with h₀|h₀
  · exact hl.front h₀
  exact ⟨fun _ hy hu=>inside h hs ht h₀ _ ⟨hy,hu⟩,fun _=>(hs.restoring ht).1⟩
end Wool
end Arch

end Chambers.Ascend.Dune
