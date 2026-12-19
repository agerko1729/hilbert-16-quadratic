import LagoonDock261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Tank
variable {X:Tank} {c:Sec} {b:Bool}
def cap (c:Sec):=1+1/c.q
def height (c:Sec):=(1+cap c)^2+cap c*|c.κ|+1
def limit (c:Sec) (m:ℝ):=1+cap c/(c.q*m)
def box (c:Sec) (m D:ℝ):Set Tank:=
   ((Icc 0 1 ×ˢ Icc 0 (limit c m)) ×ˢ (Icc 0 (limit c m) ×ˢ Icc 0 (limit c m))) ×ˢ
      (Icc (-(height c)) (height c) ×ˢ Icc 0 D)
theorem compact (c:Sec) (m D:ℝ):IsCompact (box c m D):=
  ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_Icc.prod isCompact_Icc)
namespace Sail
variable (h:X.Sail b c)
include h
theorem maximum:max 1 (X.r b)≤cap c:=by unfold cap;rw [←h.q];exact h.site.upper_r
theorem ab: X.r b*X.A c≤(1+cap c)^2:=by
  rw [←h.toLock.A h.lead.ne',cap,←h.q,show 1+(1+1/X.sheet.q)=2+1/X.sheet.q by ring]
  exact h.site.boundA
theorem spread: X.d*X.z≤|c.κ|:=by
  rcases le_or_gt X.z 0 with hz|hz
  · exact (mul_nonpos_of_nonneg_of_nonpos h.d0 hz).trans (abs_nonneg _)
  have hs:0<1-X.r b:=h.rope.rad ▸ mul_pos hz h.site.good.frequency
  have ht: X.L c<0:=neg_of_mul_neg_right (h.rope.idx.trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (by positivity))) h.site.rates.1.le
  exact (sub_neg.mp (by simpa [Tank.L] using (div_lt_iff₀ h.lead).mp ht)).le.trans (le_abs_self _)
theorem high:X.z^2+1≤height c:=by
  have hr:0<X.r b:=h.site.rates.1
  have hp:=mul_le_mul_of_nonneg_left h.spread hr.le
  have hv:=mul_le_mul_of_nonneg_right ((le_max_right ..).trans h.maximum) (abs_nonneg c.κ)
  have ha:=h.ab
  unfold A at ha
  unfold height
  linarith only [hp,hv,h.rope.idx,ha,mul_nonneg hr.le (sq_nonneg X.z)]
theorem bound {m D:ℝ} (hm:0<m) (hz:m≤X.z^2) (hd:X.d≤D):X∈box c m D:=by
  have hi:=h.site.pos
  have hk:=h.site.good
  have hp:=hk.1
  have hq:0<c.q:=h.q ▸ hp.1
  have hv:0<X.sheet.v:=one_pos.trans hi.2.2
  have hw:1<X.w:=h.site.hw
  have ha:X.w≤limit c m:=by
    have he:(X.w-1)*(c.q*m)≤cap c:=calc
      _≤c.q*(X.w-1)*X.z^2:=by linarith only [mul_le_mul_of_nonneg_left hz (mul_pos hq (sub_pos.mpr hw)).le]
      _≤_:=h.rope.upper.trans h.maximum
    unfold limit
    linarith only [(le_div_iff₀ (mul_pos hq hm)).mpr he]
  have he:X.z∈Icc (-(height c)) (height c):=by
    constructor <;> linarith only [h.high,sq_nonneg (X.z-1),sq_nonneg (X.z+1)]
  exact ⟨⟨⟨⟨hp.1.le,hp.2.le⟩,⟨hi.1.le,hk.sorted.2.2.le.trans ha⟩⟩,
    ⟨⟨hv.le,hk.sorted.2.1.le.trans ha⟩,⟨(one_pos.trans hw).le,ha⟩⟩⟩,he,h.d0,hd⟩
end Sail
structure Stern (X:Tank) (b:Bool) (c:Sec) (f:Coeff):Prop extends X.Sail b c where
  clear:X.sheet.clear
  aimed:X.sheet.aimed f
  low:c.α^2≤X.z^2
  high:X.d≤c.d
  merit:X.ell c≤c.model.first
theorem stern_compact (h:c.Live):IsCompact (closure {X:Tank|X.Stern b c f}):=by
  have hk:=compact c (c.α^2) c.d
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  exact fun _ he=>he.toSail.bound (sq_pos_of_ne_zero h.na) he.low he.high
end Lagoon.Tank
end Chambers.Sct.Inlet
