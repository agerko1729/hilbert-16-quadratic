import AscendDuneSillResponse261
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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

open Motion (col)
open Joint (loc)
open Braid (Facet)
theorem neg_swing (h:Sun p) (a:Area p):swing p<0:=by
  rw [swing_width h]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr ((cost h a).trans a.large)) (swing_small h).1
theorem neg_drift (a:Area p):drift p (total p)<0:=by
  unfold drift
  have hb:0<total p:=add_pos_of_nonneg_of_pos a.alpha (a.theta.trans a.back)
  linarith only [mul_pos a.k_pos a.theta,div_pos hb (add_pos zero_lt_one a.pos)]
structure Cue (p:Params) (i:Plane) (B:ℝ) (d:Base):Prop where
  fast:d.1<0
  slow:d.2.1<0∨total p<B
  shield:Favor p i d
  lift:∃s t,0<s∧0<t∧d=wind p s (-t)

theorem budget {E F G v u:ℝ} (hE:0<E) (hF:0<F) (hG:0<G) (hv:v<0) (hB:0<B):
    ∃s t,0<s∧0<t∧E=s*F+t*G∧(s=B*t∨B≤u)∧(v+s<0∨u<B):=by
  rcases lt_or_ge u B with h|h
  ·let t:=E/(B*F+G)
   have ht:0<t:=by unfold t;positivity
   refine ⟨B*t,t,mul_pos hB ht,ht,?_,.inl rfl,.inr h⟩
   linarith only [show t*(B*F+G)=E from div_mul_cancel₀ _ (by positivity)]
  obtain ⟨s,hs,h₁⟩:=exists_between (lt_min (div_pos hE hF) (neg_pos.mpr hv))
  obtain ⟨hr,hq⟩:=lt_min_iff.mp h₁
  refine ⟨s,(E-s*F)/G,hs,div_pos (sub_pos.mpr ((lt_div_iff₀ hF).mp hr)) hG,?_,.inr h,.inl (by linarith only [hq])⟩
  rw [div_mul_cancel₀ _ hG.ne'];ring

theorem plan (w:Facet p m x) (a:Scene p m) (h:Data p i B) (g:Gate p i) (hB:0<B):
    ∃d,Cue p i B d∧col a.thread.val (0,speedF p d) (loc p x)=0:=by
  obtain ⟨J,hJ,h₀,hr⟩:=Braid.prepare a.thread w.toSun w.edge w.flat
  have hk:0<FourCycles.Variation.κ p:=div_pos (neg_pos.mpr w.low) w.pos
  have he:=Braid.credit hJ w.toSun rfl h₀ hr hk
  have hf:0<col a.thread.val shear (loc p x):=a.thread.push w.toSun w.edge w.flat (Load.light _ 1 0 (by simp))
  have hh:0<col a.thread.val bias (loc p x):=a.thread.push w.toSun w.edge w.flat (Load.light _ 0 1 (by simp))
  obtain ⟨s,t,hs,ht,hw,hm,h₁⟩:=budget (u:=total p) he hf hh (neg_drift w.small) hB
  refine ⟨wind p s (-t),⟨neg_swing w.toSun w.small,h₁,favor g w.toSun w.small h ht hm,_,_,hs,ht,rfl⟩,?_⟩
  rw [Braid.speed_eq w.toSun]
  simp only [Braid.push,col,map_sub,map_smul,smul_eq_mul] at hw ⊢
  linarith only [hw]

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
