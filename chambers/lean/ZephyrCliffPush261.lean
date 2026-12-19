import ZephyrCliffPath261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}
open Skies.Median.Haven.Hazel (pushes bare)
local notation "DataV" => Skies.Median.Haven.Hazel.Data
open Course (Lift)
open Plateau (Permit Head)
variable {k:Base}

open Skies.Median.Haven.Yew (addscaled)
variable {u:Flight p}
theorem amplify (l:Lift u) (a:ℝ) (d:Base) (y:ℝ):
    (addscaled l l a 0).act (a • d) y=a*l.act d y:=by
  simp only [Lift.act,Course.signal,addscaled,Bautin.Sky.Pull.RV,Bautin.Sky.Pull.QV]
  dsimp;ring
theorem pushes_of (h:Permit (test k v)) (hv:v.2.2.2≤0):pushes (param v) (-turn k v):=by
  let w:=test k v
  let a:=Plateau.scale (param v)
  have ha:0<a:=h.forward
  have hk: -a*Plateau.force w=(-turn k v).2.1:=by change -a*(k.1/a)= -k.1;field_simp
  have hd: (-a) • Plateau.charge w=bare (-turn k v):=by
    change (-a) • (a⁻¹ • bare (turn k v))= -bare (turn k v)
    simp [ha.ne']
  have hw:Mesa.Push (param v) (Plateau.force w) (Plateau.charge w):=h.push rfl
  have he:0≤FourCycles.Variation.κ (param v):=by
    unfold FourCycles.Variation.κ;rw [height_eq hw.range,Shelf.height_form]
    exact div_nonneg (neg_nonneg.mpr hv) hw.pos.le
  intro u
  obtain ⟨l,r,hr,hf⟩:=Mesa.downward u hw he
  refine ⟨addscaled l l (-a) 0,a*r,mul_pos ha hr,fun y hy=>?_⟩
  rw [←hd,←hk,amplify]
  linarith only [mul_le_mul_of_nonpos_left (hf y hy) (neg_nonpos.mpr ha.le),mul_pos (mul_pos ha hr) hy]
theorem path_prior (h:Permit (test k (path k v t))) (hv:(path k v t).2.2.2≤0):Prior (path k v) t:=by
  have hc:Continuous (path k v):=by unfold path;fun_prop
  exact pressure h.toGood hc.continuousAt (track ..) (pushes_of h hv)
end Chambers.Ascend.Dune.Zephyr.Cliff