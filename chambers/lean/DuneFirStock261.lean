import DuneFirEdge261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

theorem High.stock (h:High p) (hr:Reach f p):Stock f:=by
  rcases le_or_gt p.q (1/3) with he|he
  · exact h.low hr he
  let d:=Arch.depthW p
  have hz:=Arch.depth_bound h.toSun h.angle
  have hu:Reach f (edge d p.q):=by rw [edge_self h.toSun];exact (h.port_reach hr he).2
  obtain ⟨q,hq,hb⟩:=edge_big hz ⟨he,h.right⟩
  have hi {x} (hx:x∈Icc (-p.q) (-q)):-x∈Ioo (1/3:ℝ) 1:=
    ⟨hq.1.trans_le (le_neg.mpr hx.2),(neg_le.mpr hx.1).trans_lt h.right⟩
  have hh:Reach f (edge d (-(-q))):=by
    apply travel (g:=fun x=>edge d (-x)) (by rwa [neg_neg]) (neg_le_neg hq.2.le) _
      (fun _ hx=>edge_data hz (hi hx))
    · intro x hx ht _
      exact (edge_data hz (hi (Ioc_subset_Icc_self hx))).static rfl ht
    intro x hx
    exact (edge_cont hz (hi hx)).comp (f:=fun u:ℝ=> -u) continuousAt_id.neg
  rw [neg_neg] at hh
  exact ⟨_,hb,hh⟩
end Chambers.Ascend.Dune.Glade.Fir