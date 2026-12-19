import AscendDuneLoomScene261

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

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

theorem distinct (j:Red p m x) (h:LargerSide p) (hb:0≤p.β) (he:deriv (Δ p m) x=0)
    (hy:Cross p m y) (hq:deriv (Δ p m) y=0):y=x:=by
  have hh {a b:ℝ} (ha:Cross p m a) (hg:Cross p m b) (h₁:deriv (Δ p m) a=0) (h₂:deriv (Δ p m) b=0)
      (hl:a<b):False:=by
    obtain ⟨L,R,hL,hl',hr,hleft,hright,hret⟩:=Ascend.window hg j.hot ha.ray.pos hl.le
    have hu:∀x∈Icc L R,HasRay p.field m x:=fun x hx=>hret x ⟨hL.trans_le hx.1,hx.2⟩
    have hc:=larger_bound h hb j.hot (alpha j h) (enclosed_good ha.surrounds ha.zero) ha.pos hu hleft hright
    exact hc (.inr (.inr (.inl ⟨a,b,hl,⟨⟨⟨hl',hl.trans hr⟩,sub_eq_zero.mpr ha.fix⟩,h₁⟩,
      ⟨⟨⟨hl'.trans hl,hr⟩,sub_eq_zero.mpr hg.fix⟩,h₂⟩⟩)))
  exact le_antisymm (le_of_not_gt (hh j.edge hy he hq)) (le_of_not_gt (hh hy j.edge hq he))
structure Bend (p:Params) (m:Plane) (x:ℝ):Prop extends Red p m x where
  side:LargerSide p
  beta:0<p.β
  flat:deriv (Δ p m) x=0
  bent:iteratedDeriv 2 (Δ p m) x≠0
structure Fold (a:Scene p m) (x:ℝ) where
  turn:Shelf.Site→ℝ
  smooth:AnalyticAt ℝ turn (codeP p)
  base:turn (codeP p)=x
  critical:∀ᶠw in 𝓝 (codeP p),a.slope (w,turn w)=0
  unique:∀ᶠv in 𝓝 (codeP p,x),a.slope v=0→turn v.1=v.2
variable {a:Scene p m}
theorem fold (h:Bend p m x) (a:Scene p m):Nonempty (Fold a x):=by
  have hv:AnalyticAt ℝ a.gap (codeP p,x):=(a.reg (sky h.side) h.edge.ray h.edge.zero).1
  have hs:AnalyticAt ℝ a.slope (codeP p,x):=Motion.col_reg hv _
  have hz:deriv (fun t=>a.slope (codeP p,t)) x≠0:=(a.curvature hv).trans_ne h.bent
  obtain ⟨m,hc,he,hd,hu⟩:=solve hs hz
  have hh:a.slope (codeP p,x)=0:=(a.slope_here hv).symm.trans h.flat
  rw [hh] at hd hu
  exact ⟨⟨_,hc,he,hd,hu⟩⟩
namespace Fold
variable (k:Fold a x)
def pair (w:Shelf.Site):=(w,k.turn w)
def value:=a.gap ∘ k.pair
@[simp] theorem seed:k.pair (codeP p)=(codeP p,x):=by simp [pair,k.base]
theorem pair_reg:AnalyticAt ℝ k.pair (codeP p):=analyticAt_id.prod k.smooth
theorem reg (h:Bend p m x):AnalyticAt ℝ k.value (codeP p):=
  (a.reg (sky h.side) h.edge.ray h.edge.zero).1.comp_of_eq k.pair_reg k.seed
theorem zero (h:Bend p m x):k.value (codeP p)=0:=by simp [value];exact sub_eq_zero.mpr h.edge.fix
theorem isolates (h:Bend p m x) (ht:Still p m):
    ∀ᶠw in 𝓝 (codeP p),∀y,Cross (param w) (a.mark w) y→deriv (Δ (param w) (a.mark w)) y=0→k.turn w=y:=by
  apply a.robust (Q:=fun w=>deriv (Δ (param w.1) (a.mark w.1)) w.2=0→k.turn w.1=w.2) ht h.hot.ne'
  intro y hy
  have hg:AnalyticAt ℝ a.gap (codeP p,y):=(a.reg (sky h.side) hy.ray hy.zero).1
  by_cases he:deriv (Δ p m) y=0
  · have hv:=distinct h.toRed h.side h.beta.le h.flat hy he
    subst y
    filter_upwards [k.unique,hg.eventually_analyticAt] with w hw hh he
    exact hw ((a.slope_eq hh.differentiableAt).symm.trans he)
  have hN:a.slope (codeP p,y)≠0:=(a.slope_here hg).symm.trans_ne he
  have hv:ContinuousAt a.slope (codeP p,y):=(Motion.col_reg hg _).continuousAt
  filter_upwards [hv.eventually_ne hN,hg.eventually_analyticAt] with w hw hh he
  exact (hw ((a.slope_eq hh.differentiableAt).symm.trans he)).elim
end Fold
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
