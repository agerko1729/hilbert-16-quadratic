import AscendDuneGladeGround261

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

variable {v:ℕ→Params} {a:ℕ→Plane}
def Converges (v:ℕ→Params) (p:Params):=Tendsto (fun n=>codeP (v n)) atTop (𝓝 (codeP p))
theorem fields (w:Sun p) (h:Converges v p):Tendsto (fun n=>model (v n)) atTop (𝓝 (model p)):=by
  have hq:0<(param (codeP p)).q:=w.left
  simpa [Function.comp_def] using (Shelf.works hq).tendsto.comp h
theorem marks (w:Sun p) (hv:Converges v p) (he:∀n,(v n).field.eval (a n)=0):
    ∃m:Plane,∃φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 m):=by
  have hf:LeadingRegular (model p):=fun x hx he=>w.infinity ⟨x,hx,by simp [ang,he],.inl he⟩
  obtain ⟨R,_,hR⟩ := Zeros.uniform_bound hf
  have hd := (fields w hv).eventually hR
  have hb : ∀ᶠ n in atTop, a n∈Metric.closedBall 0 R := by
    filter_upwards [hd] with n hn
    apply hn
    exact (evalu _ _).symm.trans (he n)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let k (n : ℕ) := n+N
  have hk : StrictMono k := fun i j hij => Nat.add_lt_add_right hij N
  have hs (n : ℕ) : (a ∘ k) n∈Metric.closedBall 0 R := hN (k n) (Nat.le_add_left _ _)
  obtain ⟨x,_,φ,hφ,hl⟩ := (isCompact_closedBall (0:Plane) R).tendsto_subseq hs
  exact ⟨x,k ∘ φ,hk.comp hφ,hl⟩


theorem closed_ab (w:Sun p) (h:Converges v p):
    Tendsto (fun n=>(v n).α) atTop (𝓝 p.α) ∧ Tendsto (fun n=>(v n).β) atTop (𝓝 p.β):=by
  have hq:0<(codeP p).1.1:=w.left
  have hA:0<(codeP p).2.1:=w.pos
  have hα:ContinuousAt (fun u:Shelf.Site=>(param u).α) (codeP p):=by
    simp only [Params.α,Params.R,Params.xNull_eq,Shelf.form,Params.t];fun_prop (disch:=positivity)
  have hβ:ContinuousAt (fun u:Shelf.Site=>(param u).β) (codeP p):=by
    simp only [Params.β,Params.R,Params.xNull_eq,Shelf.form,Params.t];fun_prop (disch:=positivity)
  exact ⟨by simpa [Function.comp_def] using hα.tendsto.comp h,by simpa [Function.comp_def] using hβ.tendsto.comp h⟩
theorem closed_reserve (w:Sun p) (h:Converges v p) (hu:∀n,Reserve (v n)):Reserve p:=by
  have hq:0<(codeP p).1.1:=w.left
  have hk:0<1-(codeP p).1.1:=w.k_pos
  have hD:ContinuousAt (fun u:Shelf.Site=>minimum (param u)) (codeP p):=by
    simp only [minimum,Params.θ,Params.k,Shelf.form];fun_prop (disch:=positivity)
  obtain ⟨hα,hβ⟩:=closed_ab w h
  have hE:Tendsto (fun n=>minimum (v n)) atTop (𝓝 (minimum p)):=by
    simpa [Function.comp_def] using hD.tendsto.comp h
  have hA:Tendsto (fun n=>(v n).A) atTop (𝓝 p.A):=Tendsto.fst_nhds (Tendsto.snd_nhds h)
  refine ⟨ge_of_tendsto hα (Eventually.of_forall fun n=>(hu n).1),
    le_of_tendsto_of_tendsto hE (hβ.sub (hα.div hA w.pos.ne')) (Eventually.of_forall fun n=>(hu n).2.1),?_⟩
  intro y hy
  have hP:ContinuousAt (fun u:Shelf.Site=>Φ (param u) y) (codeP p):=by
    simp only [Stream.P,Rock.L,Shelf.form,Params.t];fun_prop (disch:=positivity)
  have hh:Tendsto (fun n=>Φ (v n) y) atTop (𝓝 (Φ p y)):=by simpa [Function.comp_def] using hP.tendsto.comp h
  exact le_of_tendsto_of_tendsto hh (hα.add hβ) (Eventually.of_forall fun n=>(hu n).2.2 y hy)
theorem closed_ground (w:Sun p) (h:Converges v p) (hr:Tendsto a atTop (𝓝 m))
    (hu:∀n,Ground (v n) (a n)):Ground p m:=by
  have hq:0<(codeP p,m).1.1.1:=w.left
  have hX:ContinuousAt (fun v:Shelf.Site×Plane=>(param v.1).field.eval v.2) (codeP p,m):=by
    simp only [Params.field_eval,Shelf.form];fun_prop (disch:=positivity)
  have hh:Tendsto (fun n=>(v n).field.eval (a n)) atTop (𝓝 (p.field.eval m)):=by
    simpa [Function.comp_def] using hX.tendsto.comp (Tendsto.prodMk_nhds h hr)
  have he:p.field.eval m=0:=isClosed_singleton.mem_of_tendsto hh (Eventually.of_forall fun n=>(hu n).1)
  have hp:0≤m.2:=ge_of_tendsto hr.snd_nhds (Eventually.of_forall fun n=>(hu n).2.1.le)
  have hy:0<(codeP p,m).2.2:=hp.lt_of_ne (station w he).1.symm
  have hd:ContinuousAt (fun v:Shelf.Site×Plane=>rate (param v.1) v.2.2) (codeP p,m):=by
    simp only [rate,Confinement.slope,c₁,c₂,Params.γ,Params.t,Shelf.form];fun_prop (disch:=positivity)
  have hE:Tendsto (fun n=>rate (v n) (a n).2) atTop (𝓝 (rate p m.2)):=by
    simpa [Function.comp_def] using hd.tendsto.comp (Tendsto.prodMk_nhds h hr)
  exact ⟨he,hy,le_of_tendsto_of_tendsto hr.snd_nhds (Tendsto.fst_nhds (Tendsto.snd_nhds h))
    (Eventually.of_forall fun n=>(hu n).2.2.1),le_of_tendsto hE (Eventually.of_forall fun n=>(hu n).2.2.2)⟩

end Glade

end Chambers.Ascend.Dune
