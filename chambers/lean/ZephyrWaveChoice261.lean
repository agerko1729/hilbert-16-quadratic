import ZephyrWaveDrop261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open FourCycles (Params)
variable {m:Plane} {p:Params} {f:Coeff} {x:ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
namespace Zephyr
namespace Tidepool
open Arch.Arc.Loom (Scene)

open Stream.Rill (pt crosswind)
variable {c:Params} {d:Base} {e s:ℝ}
theorem dives_drop (h:Quiet p m x) (a:Scene p m):dives a x drop:=by
  have hv:((0:ℝ),Stream.Rill.speedF p drop)= -Ascend.bias:=by
    simp [Stream.Rill.speedF,Stream.Rill.ed,Stream.Rill.jd,drop,Ascend.bias]
  unfold dives
  rw [Stream.Rill.impulse _ h.toSun h.hit,hv,Motion.col,map_neg]
  exact neg_neg_of_pos (Slope.Ridge.priceD a h.hit h.toSun h.flat)
theorem dives.path (h:Quiet p m x) (a:Scene p m) (hd:dives a x d) (hs:s∈Icc (0:ℝ) 1):dives a x (pathD d s):=by
  rcases hs.2.eq_or_lt with rfl|he
  · simpa [pathD] using hd
  have hw:(crosswind p (pathD d s),(0:ℝ))=(1-s) • (crosswind p drop,0)+s • (crosswind p d,0):=by
    unfold pathD crosswind;ext <;> dsimp <;> ring
  unfold dives
  rw [hw,map_add,map_smul,map_smul]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr he) (dives_drop h a))
    (mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_lt hd))
theorem steer {b:Dike.Grid c} (a:Scene p m) (h:Quiet p m x) (hv:b.Valid p)
    (he:Buffer p b.T e) (hg:Soft p b.T e) (hq:p.q=c.q) (hC:p.C=c.C):
    ∃d,dives a x d ∧ 0<d.1∧Cuts b p d∧Raises p b.T e d:=by
  obtain ⟨k,w⟩:=rules h.toSun h.small h.hit h.cold h.flat.le
  obtain ⟨s,_,hu,hr⟩:=select a b w k hq hC h.hit h.flat hv hg he
  let d:=go a x s
  have ht:Tendsto (fun t:ℝ=>d+t • drop) (𝓝[>] 0) (𝓝 d):=by
    have hh:ContinuousAt (fun t:ℝ=>d+t • drop) 0:=by fun_prop
    simpa only [zero_smul,add_zero] using hh.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hp:0<d.1:=go_pos a w s
  obtain ⟨r,hr,h₁,h₂,h₃⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and
    (ht.eventually ((continuousAt_fst.eventually_const_lt hp).and (hu.near.and (hr.near h.toSun))))).exists
  refine ⟨d+r • drop,?_,h₁,h₂,h₃⟩
  have hw:(crosswind p (d+r • drop),(0:ℝ))=(crosswind p d,0)+r • (crosswind p drop,0):=by
    unfold crosswind;ext <;> dsimp <;> ring
  unfold dives
  rw [hw,map_add,map_smul,zero_pay a h.toSun h.hit h.flat,zero_add]
  exact mul_neg_of_pos_of_neg hr (dives_drop h a)
end Tidepool
end Zephyr
end Chambers.Ascend.Dune