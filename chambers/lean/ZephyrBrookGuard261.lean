import ZephyrBrookTurn261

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

namespace Brook
open Stream.Rill
variable {t:ℝ}
namespace High
variable (h:High p)
include h
theorem impulse (hy:y∈Ioo (-1:ℝ) 0) (he:Stream.P p y=p.β) (hz:Rock.K p y=0):
    0<(dir p).2.1-(dir p).1*Stream.Rill.rate p y:=by
  have hx:=response h.toSun p.β hy.2.ne
  rw [he,hz,sub_self,mul_zero,mul_zero,zero_sub,add_zero] at hx
  have hA:=h.pos
  have hr: tilt p p.β/(1+p.A)=(1+p.A)*push p:=by
    change Ascend.score p/(1+p.A)=(1+p.A)*(Ascend.score p/(1+p.A)^2)
    field_simp
  rw [hr] at hx
  have heq:(p.A-y)*((dir p).2.1-(dir p).1*Stream.Rill.rate p y)=(1+y)*push p:=by
    rw [base_eq h]
    dsimp
    linarith only [hx]
  have ht:0<1+y:=by linarith only [hy.1]
  exact pos_of_mul_pos_right (heq.trans_gt (mul_pos ht (edge h))) (sub_nonneg.mpr (hy.2.trans h.pos).le)
def leftP (p:Params) (y t:ℝ):=b p t-Stream.P (run p t) y
theorem rateP (ht:p.A≤t) (y:ℝ):HasDerivAt (leftP p y)
    (k₀ p t*((dir (run p t)).2.1-(dir (run p t)).1*Stream.Rill.rate (run p t) y)) t:=by
  rw [mul_sub,←mul_assoc,h.aD ht,one_mul,h.bD ht]
  exact (h.derivative ht).fun_sub (rateD p t y)
theorem clear (ht:p.A<t) (hg:∀u∈Ico p.A t,Good (run p u)):Wall (run p t):=by
  let c:=run p t
  have k:=h.high ht.le
  have H (y:ℝ) (hy:y∈Ico (-1:ℝ) 0):∀ᶠv in 𝓝[<] t,0≤leftP p y v:=by
    filter_upwards [Ioo_mem_nhdsLT ht] with v hv
    unfold leftP
    obtain ⟨hu,he⟩:=h.places hv.1.le
    rw [←he]
    exact (sub_pos.mpr (rear_P (hg v (Ioo_subset_Ico_self hv)) hu hy)).le
  have K (y:ℝ) (hy:y∈Ico (-1:ℝ) 0):Stream.P c y≤c.β:=by
    rw [(h.places ht.le).2]
    exact sub_nonneg.mp (ge_of_tendsto ((h.rateP ht.le _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (H y hy))
  intro y hy
  refine (K y hy).lt_of_ne ?_
  intro he
  have hl: -1<y:=hy.1.lt_of_ne (by intro h';rw [←h'] at he;exact k.away.ne (by simpa [Stream.P] using he))
  have hm:IsLocalMax (Stream.P c) y:=by
    filter_upwards [Ioo_mem_nhds hl hy.2] with z hz
    rw [he];exact K _ (Ioo_subset_Ico_self hz)
  have hi:=k.impulse ⟨hl,hy.2⟩ he ((PD c hy.2.ne).deriv.symm.trans hm.deriv_eq_zero)
  have hh:leftP p y t=0:=sub_eq_zero.mpr ((h.places ht.le).2.symm.trans he.symm)
  exact (mul_pos (h.positive ht.le) hi).not_ge (Glen.left_deriv (h.rateP ht.le y) (hh.symm ▸ H y hy))
theorem fine (hp:Good p) (ht:p.A≤t):Good (run p t):=by
  have hh:Good (run p p.A):=by rwa [h.initial hp]
  refine Duets.forever (Q:=fun u=>Good (run p u)) hh ?_ ?_ t ⟨ht,le_rfl⟩
  · intro u hu hg
    exact ((h.smooth hu.1).eventually (show Good (param (road p u)) from hg).near).mono (fun _ hg _=>hg)
  intro u hu hh
  have hk:=h.high hu.1.le
  exact good hk.toSun hk.pole hk.away hk.toDeep.limit (h.clear hu.1 hh)
end High

end Brook

end Zephyr
end Chambers.Ascend.Dune
