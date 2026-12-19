import ZephyrWaveShore261
import AscendDuneBraidDrop261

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
variable {c : Params} {z : Plane} 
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
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
def amount (T e A:ℝ):=max (T-A) 0*e
def wall (p:Params) (T e y:ℝ):=Stream.Rill.floor p (amount T e p.A,0) y
def Solid (p:Params) (T e:ℝ):=∀y∈Icc (-1:ℝ) 0,0<wall p T e y
def Soft (p:Params) (T e:ℝ):=∀y∈Icc (-1:ℝ) 0,0≤wall p T e y
theorem Solid.soft (h:Solid p T e):Soft p T e:=fun y hy=>(h y hy).le
theorem amount_pos (h:0<e) (ht:t<T):0<amount T e t:=mul_pos ((sub_pos.mpr ht).trans_le (le_max_left _ _)) h
theorem amount_down (h:0≤e) (ht:s≤t):amount T e t≤amount T e s:=
  mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_left ht _) le_rfl) h
theorem wall_value (h:Sun p) (hy:y≠0):wall p T e y=(p.R y-(p.A-y)*amount T e p.A)*y^2:=by
  simp only [wall,floor_value h hy,Stream.Rill.weight,neg_zero,zero_mul,Real.exp_zero,mul_one]
theorem Solid.exit (h:Solid p T e) (hp:Sun p) (he:0≤e):Stream.Exit p:=by
  intro y hy hz
  have hi:=h y ⟨hy,hz.le⟩
  rw [wall_value hp hz.ne] at hi
  have hv:0≤amount T e p.A:=mul_nonneg (le_max_right _ _) he
  linarith only [pos_of_mul_pos_left hi (sq_nonneg y),mul_nonneg (sub_nonneg.mpr (hz.trans hp.pos).le) hv]
theorem Soft.exit (h:Soft p T e) (hp:Sun p) (he:0<e) (ht:p.A<T):Stream.Exit p:=by
  intro y hy hz
  have hi:=h y ⟨hy,hz.le⟩
  rw [wall_value hp hz.ne] at hi
  exact (mul_pos (sub_pos.mpr (hz.trans hp.pos)) (amount_pos he ht)).trans_le (sub_nonneg.mp
    (nonneg_of_mul_nonneg_left hi (sq_pos_of_neg hz)))
theorem exit_solid (h:Stream.Exit p) (hp:Sun p) (hv:amount T e p.A=0):Solid p T e:=by
  intro y hy
  rcases hy.2.eq_or_lt with rfl|hy'
  · exact floor_zero hp
  rw [wall_value hp hy'.ne,hv,mul_zero,sub_zero]
  exact mul_pos (h _ hy.1 hy') (sq_pos_of_neg hy')
def value (p:Params) (T e:ℝ) (z:Base×ℝ):=Stream.Rill.poly p (amount T e z.1.1,0) z
theorem wall_eq (hp:Sun (Stream.Rill.body p u)):value p T e (u,y)=wall (Stream.Rill.body p u) T e y:=form_poly hp
theorem value_reg (p:Params) (T:ℝ):Continuous (fun z:ℝ×(Base×ℝ)=>value p T z.1 z.2):=by
  let g:=fun z:ℝ×(Base×ℝ)=>((amount T z.1 z.2.1.1,(0:ℝ)),z.2)
  have hv:Continuous g:=by unfold g amount;fun_prop
  exact (poly_reg p).continuous.comp hv
theorem start (hp:Good p):∀ᶠe in 𝓝 (0:ℝ),Solid p T e:=by
  have he:Solid p T 0:=exit_solid (Braid.corridor hp) hp.toSun (mul_zero _)
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have hu:Continuous (fun z:ℝ×ℝ=>value p T z.1 (Stream.Rill.read p,z.2)):=
    (value_reg _ _).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hr:Continuous (fun z:ℝ×ℝ=>wall p T z.1 z.2):=by
    simpa only [value,poly_base hp.toSun,show (Stream.Rill.read p).1=p.A from rfl,wall] using hu
  exact hr.continuousAt.eventually_mem (Ioi_mem_nhds (he y hy))
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
