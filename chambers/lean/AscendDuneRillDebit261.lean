import AscendDuneRillHigh261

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

namespace Response
open Ascend.Joint
variable {m:Joint.Maps}{D:Point→ℝ}{u:Point}
private theorem identity (hp : Sun p) (z : Plane) :
    let F := p.field
    let b := Variation.B p
    FourCycles.wedge (F.eval z) (Regular.vector p (Joint.pivot p 0) z)+
      FourCycles.wedge (F.eval z) (F.eval z-Retention.jac F z z)/(1+p.A)+
      (b.dx z*(F.eval z).1+b.dy z*(F.eval z).2-F.trace z*b.eval z)=p.R p.A/p.A*z.2*(1+z.2) := by
  let Y := Variation.Y p z
  let F := p.field
  have hD := Variation.determinant p hp.pos.ne' hp.range.2.2.2 z
  have he : Regular.vector p (Joint.pivot p 0) z=Y-(Variation.b₀ p,0)+
      (1/(1+p.A)) • (Retention.jac F z z-(2:ℝ) • F.eval z) := by
    have ha := hp.pos
    have hq := hp.left
    ext <;> simp [Y,Regular.vector,Joint.pivot,Joint.pure,bias,Params.direction,Params.k,Params.t,
      Variation.Y,F,Retention.jac,Params.field,Field.eval,Poly.eval,Poly.dx,Poly.dy] <;> field_simp <;> ring
  dsimp only
  rw [he]
  unfold Y F FourCycles.wedge
  dsimp
  linear_combination -hD

theorem debit (h : Regular m p D u) (hz : D u=0)
    (hr : Motion.col D rad u=0) (hp : Sun p) (hh : 0≤p.R p.A) (hu : u.2=base p) :
    Motion.col D (Joint.pivot p 0) u≤0 ∧ (0<p.R p.A→Motion.col D (Joint.pivot p 0) u<0) := by
  let F := p.field
  let b := Variation.B p
  let v := Joint.pivot p 0
  let z := m.run u
  let w := m.weight p u
  let X := fun t => w t*(FourCycles.wedge (F.eval (z t)) (m.column u v t)+
    FourCycles.wedge (F.eval (z t)) (z t)/(1+p.A)+b.eval (z t))
  have hd (t : ℝ) (ht : t∈Icc 0 (m.time u)) : HasDerivAt X (w t*(p.R p.A/p.A*(z t).2*(1+(z t).2))) t := by
    have dc := h.columnD ht v
    have hs := h.solution ht
    have hw := h.weightD ht
    rw [hu,original] at dc hs hw
    have hh' : HasDerivAt z (Retention.jac F (z t) (z t)+(F.eval (z t)-Retention.jac F (z t) (z t))) t :=
      hs.congr_deriv (by dsimp [F,z];abel)
    have ha := Retention.variation_rate F hs dc
    have hb := (Retention.variation_rate F hs hh').div_const (1+p.A)
    have hc : HasDerivAt (fun t => b.eval (z t)) (b.dx (z t)*(F.eval (z t)).1+b.dy (z t)*(F.eval (z t)).2) t :=
      (Retention.field_rate ⟨b,b⟩ hs).fst
    apply (hw.fun_mul ((ha.fun_add hb).fun_add hc)).congr_deriv
    have he := identity hp (z t)
    dsimp only [w,z,v,F,b] at he ⊢
    linear_combination m.weight p u t*he

  let T:=m.time u
  have ht:0<T:=h.period_pos
  have h₀:m.run u 0=m.sec u:=h.start.self_of_nhds
  have he:X 0-X T= Motion.col D v u*m.normal p u:=by
    simp only [T,X,z,w,h.terminal hz v,h.closed hz,Regular.weight_zero,
      Basin.weighted_unit h hz hr,h₀,one_mul,hu,original]
    unfold Motion.col Maps.normal
    rw [hu,original]
    unfold F FourCycles.wedge
    dsimp
    ring
  have hs:ContinuousOn X (Icc 0 T):=fun _ h=>(hd _ h).continuousAt.continuousWithinAt
  have hm:MonotoneOn X (Icc 0 T):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hs (fun _ ht=>(hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd _ (interior_subset ht)).deriv]
    have hz:0<(z t).2:=h.upper t (interior_subset ht)
    have hw:0<w t:=Real.exp_pos _
    have hv:=hp.pos
    positivity
  have hx:=hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  refine ⟨nonpos_of_mul_nonpos_left (he.symm.trans_le (sub_nonpos.mpr hx)) h.orientation,fun hh=>?_⟩
  have hm:StrictMonoOn X (Icc 0 T):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hs
    intro t ht
    rw [(hd _ (interior_subset ht)).deriv]
    have hz:0<(z t).2:=h.upper t (interior_subset ht)
    have hw:0<w t:=Real.exp_pos _
    have hv:=hp.pos
    positivity
  have hx:=hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  exact neg_of_mul_neg_left (he.symm.trans_lt (sub_neg.mpr hx)) h.orientation.le
end Response
end Stream.Rill
end Chambers.Ascend.Dune
