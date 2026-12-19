import SkiesHazelChoose261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)
open Basin.Peak (tail tail_le)
open Motion (col col_reg)
open Willow (Center)
variable {a:Data→Plane} {q k:Data}
local notation "Solo" => Holly.Alone
open Willow (Ready alone_ready zone Fix fix)
variable {D:View→ℝ}

structure Face (p:Params) (a:Data→Plane) (D:View→ℝ) (q:Data) (r:ℝ):Prop where
  diff:DifferentiableAt ℝ D (r,q)
  read:0<r→HasRay (fitP p q).field (a q) r∧∃c>0,δ (fitP p q).field (a q) r=c*D (r,q)∧
    (D (r,q)=0→deriv (δ (fitP p q).field (a q)) r=c*col D radialV (r,q))
structure Chart (p:Params) (a:Data→Plane) (x:ℝ) (D:View→ℝ):Prop where
  reg:ContDiffAt ℝ 2 D (site p x)
  center:Center p (a (loadP p)) x
  see:∀ᶠw in 𝓝 (site p x),Face p a D w.2 w.1
  enter:∀ᶠw in 𝓝 (loadP p),(x=0→D (0,w)<0)→0<(fitP p w).α
  pre:∀ᶠw in 𝓝 (loadP p),Solo (fitP p w) (a w)→x=0→D (0,w)<0
  inner:∀T∈𝓝 x,∃l∈T,0≤l∧(l<x∨l=0∧x=0)∧(∀ᶠw in 𝓝 (loadP p),Solo (fitP p w) (a w)→ D (l,w)<0)
namespace Face
variable (h:Face p a D q r)
include h
theorem level (hr:Cross (fitP p q) (a q) r):D (r,q)=0:=by
  obtain ⟨_,c,hc,he,_⟩:=h.read hr.ray.pos
  exact (mul_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr hr.fix))).resolve_left hc.ne'
theorem touch (hr:Touch (fitP p q) (a q) r):D (r,q)=0∧col D radialV (r,q)=0:=by
  have hz:=h.level hr.hit
  obtain ⟨_,c,hc,_,he⟩:=h.read hr.hit.ray.pos
  exact ⟨hz,(mul_eq_zero.mp ((he hz).symm.trans hr.slope)).resolve_left hc.ne'⟩
theorem sharp (hg:Solo (fitP p q) (a q)) (hr:Cross (fitP p q) (a q) r):0<col D radialV (r,q):=by
  obtain ⟨_,c,hc,_,he⟩:=h.read hr.ray.pos
  exact pos_of_mul_pos_right ((he (h.level hr)).symm.trans_gt (hg.sharp hr)) hc.le
theorem cross (hg:Solo (fitP p q) (a q)) (hr:0<r) (he:D (r,q)=0):Cross (fitP p q) (a q) r:=by
  obtain ⟨hr,c,_,hj,_⟩:=h.read hr
  rw [he,mul_zero] at hj;exact ⟨hg.zero,hg.pos,hr,sub_eq_zero.mp hj⟩
end Face
theorem signs (h:Solo (fitP p q) (a q)) (hr:0<r) (ht:r<t) (hh:∀s∈Icc r t,Face p a D q s)
    (he:0≤D (r,q)):0<D (t,q):=by
  obtain ⟨_,u,hu,hj,_⟩:=(hh _ (left_mem_Icc.mpr ht.le)).read hr
  obtain ⟨_,v,hv,hk,_⟩:=(hh _ (right_mem_Icc.mpr ht.le)).read (hr.trans ht)
  have ht:=h.signs ht (fun s hs=>((hh _ hs).read (hr.trans_le hs.1)).1) (hj.symm ▸ mul_nonneg hu.le he)
  exact pos_of_mul_pos_right (hk.symm.trans_gt ht) hv.le
end Chambers.Skies.Median.Haven.Hazel