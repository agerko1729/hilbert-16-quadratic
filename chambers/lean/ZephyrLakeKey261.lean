import ZephyrLake261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Lake
variable {u:ℝ}
namespace Pair
variable (h:Pair p u)
include h
theorem zeros (hy:y=p.A∨y=root u):p.R y=0:=by
  have hn:y≠0:=hy.elim (fun h'=>h'.trans_ne h.sun.pos.ne') (fun h'=>h'.trans_ne (below h.unit).ne)
  have hh:=h.force hn
  apply (mul_eq_zero.mp (show p.R y*y^2=0 from ?_)).resolve_right (pow_ne_zero _ hn)
  rw [hh]
  rcases hy with e|e <;>simp [e]
theorem root_eq (hp:Pure (model p)) (hz:y≠0) (he:p.R y=0):y=p.A∨y=root u:=by
  rcases hz.lt_or_gt with hy|hy
  · right
    have he':=h.zeros (.inr rfl)
    rcases lt_trichotomy y (root u) with heq|heq|heq
    · exact ((Dune.rise hp (below h.unit) heq he.ge).ne' he').elim
    · exact heq
    exact ((Dune.rise hp hy heq he'.ge).ne' he).elim
  left
  have he':=h.zeros (.inl rfl)
  rcases lt_trichotomy y p.A with heq|heq|heq
  · exact ((fall hp hy heq he.le).ne he').elim
  · exact heq
  exact ((fall hp h.sun.pos heq he'.le).ne he).elim
theorem plus:0<F p u p.A 0:=by
  have hq:=h.sun.left
  have hA:=h.sun.pos
  have hu:=h.unit.1
  simp only [F,Params.t,mul_zero,zero_pow (by decide : 2≠0),zero_add]
  positivity
theorem nz (hp:Pure (model p)) (y:ℝ):F p u p.A y≠0:=by
  intro he
  have hv:y≠0:=by rintro rfl;exact h.plus.ne' he
  have hr:=h.force hv
  rw [he,mul_zero] at hr
  have hz:=(mul_eq_zero.mp hr).resolve_right (pow_ne_zero _ hv)
  have hh:=h.slope_eq hv (h.root_eq hp hv hz)
  rw [he,mul_zero] at hh
  have hd:=(mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ hv)
  have he:p.field.eval (p.xNull y,y)=0:=by rw [p.field_nullcline hv,hz];rfl
  have hk:0<p.field.det (p.xNull y,y):=(determinant ..).trans_gt (hp _ ((evalu ..).symm.trans he))
  rw [(station h.sun he).2.2.2.1,hd,mul_zero] at hk
  exact lt_irrefl _ hk
theorem positive (hp:Pure (model p)) (y:ℝ):0<F p u p.A y:=by
  by_contra! hn
  have hc:Continuous (F p u p.A):=by unfold F;fun_prop
  obtain ⟨z,hz⟩:=intermediate_value_univ y 0 hc ⟨hn,h.plus.le⟩
  exact h.nz hp _ hz
end Pair

theorem pair (h:Good p) (hw:p.α=0):∃u,Pair p u:=by
  obtain ⟨z,hl,he⟩:=h.rear
  have hR:0<p.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.away
  have hz:=(station h.toSun he).2.2.1
  have hv:z.2< -1:=lt_of_not_ge (fun hn=>((hn.eq_or_lt.elim (fun hu=>hu ▸ hR)
    (fun hu=>Dune.rise h.pure hl hu hR.le)).ne' hz))
  let u:ℝ:=1/(-z.2)
  have hu:u∈Ioo 0 1:=⟨one_div_pos.mpr (neg_pos.mpr hl),(div_lt_one (neg_pos.mpr hl)).mpr (by linarith only [hv])⟩
  have hx:root u=z.2:=by simp [root,u]
  have hb:=balance (p:=p) hu.1 hl.ne
  rw [hx,sub_self,zero_mul] at hb
  have hc:=Stream.Rill.force' h.toSun hl.ne
  rw [hz,Stream.Rill.total,Stream.Rill.H, (h.rest hw).flat,hw,zero_add,add_zero] at hc
  refine ⟨u,h.toSun,hw,hu,?_⟩
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hc.symm).resolve_left (sub_pos.mpr (hl.trans h.pos)).ne')).trans
    (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (pow_ne_zero _ hl.ne))).symm
end Lake

end Zephyr
end Chambers.Ascend.Dune
