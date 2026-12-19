import AscendDuneSpurWheel261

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

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

namespace Close
open Motion (Fix)
variable {y L R :ℝ} {D G:ℝ→ℝ}

def pivot (p:Params) (x:ℝ):Pair:=(codeP p,x)
def axis (p:Params) (d:Base):Pair:=(colMap,0)
where colMap:=fderiv ℝ (map p) (bp p) d

set_option maxHeartbeats 1600000 in
theorem lineage (j:Tip p m x) (a:Scene p m) (d:Base):
    col a.gap (axis p d) (pivot p x)=col a.thread.val (0,d) (loc p x) ∧
    col a.slope (axis p d) (pivot p x)=col (slope a.thread.val) (0,d) (loc p x):=by
  let b:=fun t:ℝ=>bp p+t • d
  have h:HasDerivAt b d 0:=by simpa [b] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add (bp p)
  have he:b 0=bp p:=by simp [b]
  let v:=fun t:ℝ=>(x,b t)
  let w:=fun t:ℝ=>(map p (b t),x)
  have hv:HasDerivAt v (0,d) 0:=(hasDerivAt_const _ _).prodMk h
  have hw:HasDerivAt w (axis p d) 0:=((map_reg p _).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h he.symm).prodMk
    (hasDerivAt_const _ _)
  have hv₀:v 0=loc p x:=by simp [v,loc,he]
  have hw₀:w 0=pivot p x:=by simp [w,pivot,he]
  have hK {D:Point→ℝ} {G:Pair→ℝ} (hd:AnalyticAt ℝ D (loc p x)) (hg:AnalyticAt ℝ G (pivot p x))
      (hh:G ∘ w=ᶠ[𝓝 0] D ∘ v):col G (axis p d) (pivot p x)=col D (0,d) (loc p x):=
    (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw hw₀.symm).unique
      ((hd.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hv₀.symm).congr_of_eventuallyEq hh)
  have hD:=j.reg a.thread
  have hG:AnalyticAt ℝ a.gap (pivot p x):=(a.reg (sky j.side) j.edge.ray j.edge.zero).1
  refine ⟨hK hD hG (Eventually.of_forall (fun t=>(a.thread_eq (v t)).symm)),
    hK (Motion.col_reg hD _) (Motion.col_reg hG _) ?_⟩
  rw [←hv₀] at hD
  rw [←hw₀] at hG
  filter_upwards [hv.continuousAt.eventually hD.eventually_analyticAt,hw.continuousAt.eventually hG.eventually_analyticAt] with t hD hG
  change a.slope (w t)=slope a.thread.val (v t)
  rw [←a.slope_eq hG.differentiableAt,←slopeD hD.differentiableAt]
  have hh:(fun s=>a.thread.val (s,(v t).2))=Δ (param (w t).1) (a.mark (w t).1):=by
    funext s;exact a.thread_eq (s,b t)
  rw [hh]

def axisA (a:Scene p m) (x:ℝ):=axis p (-(adj a.thread.val (Joint.pure p) (loc p x)).2)
def axisJ (p:Params):=axis p bias.2
abbrev Slide (a:Scene p m) (x:ℝ):=Fix a.gap (pivot p x) (axisA a x) (axisJ p)
theorem exists_slide (j:Tip p m x) (a:Scene p m):Nonempty (Slide a x):=by
  have hb:0<col a.gap (axisJ p) (pivot p x):=(lineage j a _).1.trans_gt (j.light a.thread)
  exact Motion.fix (a.reg (sky j.side) j.edge.ray j.edge.zero).1 _ _ hb.ne'

variable (k:Slide a x)
theorem sticky (z:Pair) (t:ℝ):(k.path (z,t)).2=z.2:=by simp [Fix.path,Motion.travel,axisA,axisJ,axis]
theorem shifts (j:Tip p m x):deriv (fun t=>a.slope (k.path (pivot p x,t))) 0<0:=by
  have ha:AnalyticAt ℝ a.gap (pivot p x):=(a.reg (sky j.side) j.edge.ray j.edge.zero).1
  have hb:0<col a.gap (axisJ p) (pivot p x):=(lineage j a _).1.trans_gt (j.light a.thread)
  let D:=a.thread.val
  let v:=adj D (Joint.pure p) (loc p x)
  have he:(0,-v.2)= -v:=by ext <;> simp [v,adj,Joint.pure,bias]
  have hy:col D v (loc p x)=0:=by
    simp only [v,adj,col,map_sub,map_smul,smul_eq_mul]
    have hK:fderiv ℝ D (loc p x) bias≠0:=(j.light a.thread).ne'
    rw [div_mul_cancel₀ _ hK,sub_self]
  have hA:col a.gap (axisA a x) (pivot p x)=0:=by
    rw [axisA,(lineage j a _).1,he]
    exact (map_neg _ _).trans (by rw [show fderiv ℝ D (loc p x) v=0 from hy,neg_zero])
  have hV:=k.velocity ha hb.ne'
  simp only [hA,zero_div,zero_smul,sub_zero] at hV
  have hD:HasDerivAt (fun t=>a.slope (k.path (pivot p x,t))) (col a.slope (axisA a x) (pivot p x)) 0:=
    (Motion.col_reg ha _).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hV k.origin.symm
  rw [hD.deriv,axisA,(lineage j a _).2,he]
  change fderiv ℝ (slope D) (loc p x) (-v)<0
  rw [map_neg,neg_neg_iff_pos]
  exact pos_of_mul_pos_left ((rank_eq (j.reg _) (j.light _)).trans_gt (j.improve _)) (j.light _).le

end Close

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
