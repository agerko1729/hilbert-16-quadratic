import AscendDuneBraidSmall261
import AscendDuneRillFrame261
import AscendBasinBounds261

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

open Stream.Rill (pt Pack)
theorem survives {g:ℕ→Base} {u:Base} (h:Tendsto g atTop (𝓝 u)) (hr:∀n,Area (Stream.Rill.body p (g n))):Area (Stream.Rill.body p u):=by
  have hi:Basin.Index p:=⟨(hr 0).low,(hr 0).high,(hr 0).ne,(hr 0).force,(hr 0).theta⟩
  have hh:Continuous (fun v=>base (Stream.Rill.body p v)):=by
    simp only [base,Stream.Rill.body,Stream.Rill.frame,Shelf.form]
    fun_prop
  exact Basin.Area.survives hi (hh.continuousAt.tendsto.comp h) hr
theorem tight (w:Sun p) (h:Area p) {q:ℕ→Params} {z:ℕ→Plane} {r:ℕ→ℝ}
    (hs:∀n,Sun (q n)) (ha:∀n,Area (q n)) (ht:Tendsto (fun n=>codeP (q n)) atTop (𝓝 (codeP p)))
    (hx:∀n,Cross (q n) (z n) (r n)) (hn:∀n,deriv (Δ (q n) (z n)) (r n)≤0):
    ∃m x,Bay p m ∧ pt p x∈closure (Set.range (fun n=>pt (q n) (r n))) ∧
      ((x=0∧p.field.trace m=0) ∨ Cross p m x):=by
  obtain ⟨m,he,hy⟩:=w.forward
  let b:=bay w h hy he
  obtain ⟨a⟩:=scene w hy he b.positive
  have hv:0<(a.mark (codeP p)).2:=by rw [a.point];exact hy
  have hm:Tendsto z atTop (𝓝 m):=by
    rw [←a.point]
    apply (a.smooth.continuousAt.tendsto.comp ht).congr'
    filter_upwards [ht.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds hv)),ht.eventually a.solved] with n hy' he'
    rw [Shelf.recover] at he'
    exact (bay (hs n) (ha n) (hx n).pos (hx n).zero).unique _ hy' he'
  let P:Pack:=⟨p,m,b,h.theta,q,z,r,ht,hm,hx,hn⟩
  obtain ⟨φ,hφ,x,hx,hh⟩:=P.tight
  have h₁:Tendsto (fun n=>pt (q (φ n)) (r (φ n))) WideLast.tail (𝓝 (pt p x)):=
    ((ht.comp hφ.tendsto_atTop).mono_left WideLast.tail_le).prodMk_nhds hh
  exact ⟨m,x,b,mem_closure_of_tendsto h₁ (Eventually.of_forall (fun n=>⟨_,rfl⟩)),hx⟩

end Braid
end Chambers.Ascend.Dune
