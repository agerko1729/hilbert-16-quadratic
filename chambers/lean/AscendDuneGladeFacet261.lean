import AscendDuneGladePin261
import AscendDuneBraidFacet261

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

open Arch.Arc.Loom
open Motion (col)
open Joint (loc)

structure Facet (p:Params) (m:Plane) (x:ℝ):Prop extends Good p where
  angle:p.θ<0
  edge:Cross p m x
  flat:deriv (Δ p m) x=0
  bent:iteratedDeriv 2 (Δ p m) x<0
theorem bent (h:FourCycles.One.Stable.Neutral p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    iteratedDeriv 2 (Δ p m) x<0:=by
  have ha:=(hx.ray.regular hx.zero).1
  have h₂:=gap_derivs ha
  change deriv (Δ p m) x=_ ∧ deriv (deriv (Δ p m)) x=_ at h₂
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  exact h₂.2.trans_lt (h _ _ hx (sub_eq_zero.mp (h₂.1.symm.trans hd)))
theorem Pin.facet (h:Pin f p m x):Facet p m x:=by
  obtain ⟨_,j⟩:=h.toEdge.rail
  exact ⟨h.toGood,h.angle,h.edge,h.flat,bent (opposite_neutral j.repr j.sink) h.edge h.flat⟩
theorem Pin.only (h:Pin f p m x) (hy:Cross p m y):y=x:=by
  obtain ⟨_,j⟩:=h.toEdge.rail
  by_contra he
  rcases (show y≠x from he).lt_or_gt with hv|hv
  ·exact (rigid j h.cold ⟨y,x,hy,h.edge,hv⟩).2.1.ne h.flat
  exact (rigid j h.cold ⟨x,y,h.edge,hy,hv⟩).1.ne' h.flat
theorem fold (h:Facet p m x) (a:Scene p m):Nonempty (Fold a x):=by
  have hv:AnalyticAt ℝ a.gap (codeP p,x):=(a.reg h.toSun h.edge.ray h.edge.zero).1
  have hs:AnalyticAt ℝ a.slope (codeP p,x):=Motion.col_reg hv _
  have hz:deriv (fun t=>a.slope (codeP p,t)) x≠0:=(a.curvature hv).trans_ne h.bent.ne
  obtain ⟨m,hc,he,hd,hu⟩:=solve hs hz
  have hh:a.slope (codeP p,x)=0:=(a.slope_here hv).symm.trans h.flat
  rw [hh] at hd hu
  exact ⟨⟨_,hc,he,hd,hu⟩⟩
variable {a:Scene p m}
theorem velocity (k:Fold a x) (h:Facet p m x) {g:ℝ→Base}{d:Base}
    (hd:HasDerivAt g d t) (hg:g t=Ascend.base p):
    HasDerivAt (fun y=>k.value (map p (g y))) (col a.thread.val (0,d) (loc p x)) t:=by
  let v:=map p ∘ g
  have hv:v t=codeP p:=by simp [v,hg]
  have hD: DifferentiableAt ℝ v t:=(map_reg p _).differentiableAt.comp t hd.differentiableAt
  have hr: DifferentiableAt ℝ (k.turn ∘ v) t:=by
    have he:DifferentiableAt ℝ k.turn (v t):=by rw [hv];exact k.smooth.differentiableAt
    exact he.comp t hD
  let b:=deriv (k.turn ∘ v) t
  let q:=fun y=>(k.turn (v y),g y)
  have hh:HasDerivAt q (b,d) t:=hr.hasDerivAt.prodMk hd
  have he:q t=(x,Ascend.base p):=by simp only [q,hv,hg,k.base]
  have hA:AnalyticAt ℝ a.thread.val (x,Ascend.base p):=(a.thread.reg h.edge.ray h.edge.zero).1
  have hT:=hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t hh he.symm
  have hs:col a.thread.val rad (x,Ascend.base p)=0:=by
    rw [←radial hA.differentiableAt]
    simpa only [Load.Thread.here] using h.flat
  have hF:a.thread.val ∘ q=(fun y=>k.value (map p (g y))):=by
    funext y;exact a.thread_eq (q y)
  rw [hF] at hT
  apply hT.congr_deriv
  have ht:(b,d)=(0,d)+b • rad:=by simp [rad]
  unfold col loc at *
  rw [ht,map_add,map_smul,hs,smul_zero,add_zero]

theorem passes (k:Fold a x) (h:Facet p m x):
    0<deriv (k.value ∘ vertical (codeP p)) 0:=by
  let g:=fun t:ℝ=>(p.A,p.e,p.j+t)
  have hd:HasDerivAt g (0,0,1) 0:=(hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk ((hasDerivAt_id' 0).const_add p.j))
  have he:g 0=Ascend.base p:=by simp [g,Ascend.base]
  have hh:=velocity k h hd he
  simp only [g,vertical_eq] at hh
  exact hh.deriv.trans_gt (a.thread.push h.toSun h.edge h.flat (Load.light _ 0 1 (by simp)))

theorem regular (k:Fold a x) (h:Facet p m x):AnalyticAt ℝ k.value (codeP p):=
  (a.reg h.toSun h.edge.ray h.edge.zero).1.comp_of_eq k.pair_reg k.seed
theorem zero (k:Fold a x) (h:Facet p m x):k.value (codeP p)=0:=by
  simp [Fold.value];exact sub_eq_zero.mpr h.edge.fix
theorem Pin.still (h:Pin f p m x):Still p m:=⟨h.toGood,h.safe,h.edge.zero,h.edge.pos⟩
theorem isolate (k:Fold a x) (h:Pin f p m x):
    ∀ᶠw in 𝓝 (codeP p),∀y,Cross (param w) (a.mark w) y→deriv (Δ (param w) (a.mark w)) y=0→k.turn w=y:=by
  apply a.robust (Q:=fun w=>deriv (Δ (param w.1) (a.mark w.1)) w.2=0→k.turn w.1=w.2) h.still h.cold.ne
  intro y hy
  have hv:=h.only hy
  subst y
  filter_upwards [k.unique,(a.reg h.toSun h.edge.ray h.edge.zero).1.eventually_analyticAt] with w hw hh he
  exact hw ((a.slope_eq hh.differentiableAt).symm.trans he)


end Glade

end Chambers.Ascend.Dune
