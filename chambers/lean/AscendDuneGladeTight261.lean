import AscendDuneGladeBase261
import AscendDuneGladePack261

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
open Dune.Stream (lo D₁ E₁)
local notation "Φ"=>Stream.P
open Stream.Rill (total)
variable {P:Positive.Profile}

abbrev Row:=Shelf.Site×ℝ
def pt (p:Params) (x:ℝ):Row:=(codeP p,x)
variable {S: Set Row}
theorem tight (w:Sun p) (ht:p.θ<0)
    (hz:∃ᶠu in 𝓝 (codeP p),∃m x,Edge (param u) m x ∧ pt (param u) x∈S):
    ∃m x,BasePoint p m ∧ ((x=0∧p.α=0) ∨ Cross p m x) ∧ pt p x∈closure S:=by
  obtain ⟨u,hu,h₀⟩:=mem_closure_iff_seq_limit.mp (mem_closure_iff_frequently.mpr hz)
  choose m x e hS using hu
  let v:=fun n=>param (u n)
  have hv:Converges v p:=by simpa [Converges,v] using h₀
  have hr:=closed_reserve w hv fun n=>(e n).point.box
  obtain ⟨z,φ,hφ,hm⟩:=marks w hv (fun n=>(e n).edge.zero)
  have hF:Converges (v ∘ φ) p:=Tendsto.comp hv hφ.tendsto_atTop
  have hG:=closed_ground w hF hm (fun n=>(e (φ n)).point.base)
  let k:BasePoint p z:=⟨w,ht,hr,hG⟩
  let Q:Pack:=⟨p,z,k,v ∘ φ,m ∘ φ,x ∘ φ,hF,hm,fun n=>(e (φ n)).edge,fun n=>(e (φ n)).climb⟩
  obtain ⟨ψ,hψ,c,hc,hX⟩:=Q.tight
  refine ⟨z,c,k,?_,?_⟩
  · rcases hc with ⟨rfl,hh⟩|hh
    · exact .inl ⟨rfl,le_antisymm (le_of_not_gt (fun hn=>(k.cold hn).ne hh)) hr.1⟩
    exact .inr hh
  exact isClosed_closure.mem_of_tendsto
    (((Tendsto.comp hF hψ.tendsto_atTop).mono_left WideLast.tail_le).prodMk_nhds hX)
    (Eventually.of_forall fun n=>subset_closure (hS (φ (ψ n))))
theorem desk_of_touch (w:Sun p) (ht:p.θ<0) (ha:0<p.α) (hb:Fence.Two.Below p)
    (hh:∃ᶠv in 𝓝 (codeP p),Rig 2 true (param v) ∧ (param v).θ<0):∃m,Desk p m ∧ p.field.trace m<0:=by
  have he:∃ᶠv in 𝓝 (codeP p),∃m x,Edge (param v) m x∧pt (param v) x∈univ:=by
    apply hh.mono
    rintro v ⟨hh,ht⟩
    obtain ⟨m,x,hx⟩:=edge hh ht
    exact ⟨m,x,hx,mem_univ _⟩
  obtain ⟨m,_,k,hc,_⟩:=tight w ht he
  exact ⟨m,k.desk ha hb (hc.resolve_left (fun hh=>ha.ne' hh.2)),k.cold ha⟩

end Glade

end Chambers.Ascend.Dune
