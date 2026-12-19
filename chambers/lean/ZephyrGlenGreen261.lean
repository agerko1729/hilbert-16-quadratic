import ZephyrGlenPath261
import AscendDuneRillCurrent261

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
variable {p d:Params} {s w:ℝ}

namespace Glen
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
open Stream (Narrow)
def bed (p:Params) (i:Plane) (y:ℝ):=(p.β-Stream.Rill.weight i y)*y^2-Stream.Rill.Pi p y
def Green (p:Params) (i:Plane):=∀y∈Icc (-1:ℝ) p.A,0<bed p i y
theorem soil (hy:y≠0):bed p i y=(p.β-Stream.Rill.weight i y-Stream.P p y)*y^2:=by
  rw [bed,Pi_value hy];ring
theorem gate (h:Sun p):0<bed p i 0:=by
  have he:=floor_zero (i:=i) h
  apply pos_of_mul_pos_right _ h.pos.le
  simpa [Stream.Rill.floor,bed] using he
theorem about (h:Sun p) (hp:p.α=0) (ht:0<p.θ) (hb:0<p.β) (he:Ascend.score p≤0):Slim p:=by
  have hq:=h.left
  have hk:=h.k_pos
  have ha:=h.pos
  unfold Ascend.score at he
  have hh:0<p.k*(1+p.A)^2*p.θ:=by positivity
  have hn:p.q*p.A-p.k<0:=neg_of_mul_neg_left (by linarith only [he,hh]) hb.le
  have hv:p.θ*(1+p.A)≤p.α+p.β:=by
    rw [hp,zero_add]
    apply (mul_le_mul_iff_right₀ hk).mp
    linarith only [he,show 0<p.q*p.A*p.β by positivity,show 0<p.k*(1+p.A)*p.θ*p.A by positivity]
  refine ⟨⟨h,ht,hp.le,hv⟩,fun _=>⟨?_,?_⟩⟩
  · change 0<p.k-p.q*p.A;linarith only [hn]
  unfold Stream.gauge;rw [hp,zero_add];linarith only [he]
theorem green_good (h:Sun p) (hp:p.α=0) (ht:0<p.θ) (hg:Green p i) (he:Ascend.score p≤0) (hi:0< i.1):Good p:=by
  have hz:Stream.Rill.H p=0:=by unfold Stream.Rill.H;rw [Stream.start h,hp];simp
  have ha:Guard p i:=by
    intro y hy
    rw [Stream.Rill.floor,total,hp,hz,zero_add,zero_mul,add_zero]
    exact mul_nonneg (sub_nonneg.mpr hy.2) (hg y hy).le
  have hb:0<p.β:=div_pos (ha.pos hi h le_rfl (by linarith only [h.pos]) (by norm_num)) (add_pos zero_lt_one h.pos)
  exact ha.good hi (about h hp ht hb he)
theorem initial_green (h:Air p) (N:ℝ):∀ᶠk in 𝓝 (0:ℝ),Green p (k,N):=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have hf:ContinuousAt (fun w:Plane=>bed p (w.1,N) w.2) (0,y):=by
    unfold bed Stream.Rill.weight Stream.Rill.Pi Stream.Rill.L;fun_prop
  apply hf.eventually_mem (Ioi_mem_nhds (show 0<bed p (0,N) y from ?_))
  rcases eq_or_ne y 0 with rfl|hn
  · exact gate h.toSun
  rw [soil hn,Stream.Rill.weight,zero_mul,sub_zero]
  exact mul_pos (sub_pos.mpr (Arch.ramp h.toGood h.level hy hn)) (sq_pos_of_ne_zero hn)

end Glen

end Zephyr
end Chambers.Ascend.Dune
