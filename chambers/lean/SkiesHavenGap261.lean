import SkiesHavenBay261
import AscendWeakBound261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open FourCycles FourCycles.Saddle
variable {p:Params} {x l n:ℝ}
def smoothF (p:Params) (y:ℝ):= -p.γ*F p y-p.θ*S p y+p.β*Saddle.J p y
theorem agrees (h:p.saddleRange) (hq:0<p.q) (ha:p.α=0) (hx:0<x) (hn:x≠p.A):
    W p x=smoothF p x:=by
  rw [force_regular p h.1 h.2.1 h.2.2.1 (by linarith) h.2.2.2 hx hn,ha,zero_mul,add_zero];rfl
theorem smooth_c (h:p.saddleRange) (hq:0<p.q) (hx:0<x):ContinuousAt (smoothF p) x:=by
  have hf:=F_deriv_regular p h.2.1 h.2.2.1 (by linarith) hx
  exact (((hf.const_mul (-p.γ)).sub ((S_deriv p hx).const_mul p.θ)).add ((J_deriv p hx).const_mul p.β)).continuousAt
theorem smooth_d (h:p.saddleRange) (hq:0<p.q) (ha:p.α=0) (hx:0<x) (hn:x≠p.A):
    HasDerivAt (smoothF p) (slope p x*heightD p x) x:=by
  apply (W_deriv_all p h (by linarith) hx hn).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx,eventually_ne_nhds hn] with y hy he using (agrees h hq ha hy he).symm
theorem slope_eq (h:p.saddleRange) (hq:0<p.q) (ha:p.α=0) (hl:0<l) (hn:l<n) (hv:p.A∉Ioo l n):
    ∃u∈Ioo l n,(height p n-height p l)*slope p u=smoothF p n-smoothF p l:=by
  obtain ⟨t,ht,hm⟩:=exists_ratio_hasDerivAt_eq_ratio_slope (smoothF p) (fun t=>slope p t*heightD p t)
    hn (fun t ht=>(smooth_c h hq (hl.trans_le ht.1)).continuousWithinAt)
    (fun t ht=>smooth_d h hq ha (hl.trans ht.1) (fun e=>hv (e ▸ ht))) (height p) (heightD p)
    (fun t ht=>(height_derivative p h (hl.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht=>height_derivative p h (hl.trans ht.1))
  refine ⟨t,ht,mul_right_cancel₀ (heightD_ne p (hl.trans ht.1) (fun e=>hv (e ▸ ht))) ?_⟩
  simpa only [mul_assoc] using hm
theorem gap (h:Definite.Small p) (ha:p.α=0) (s:Flights p):Oblique.Paired.gap p:=by
  by_contra hg
  obtain ⟨l,n,hl,h₁,h₂,he,hw⟩:=s.matched.1
  rw [agrees h.range h.q ha hl h₁.ne,agrees h.range h.q ha (h.A.trans h₂) h₂.ne'] at hw
  obtain ⟨a,ha',hf⟩:=slope_eq h.range h.q ha hl h₁ (fun e=>e.2.false)
  obtain ⟨b,hb,hr⟩:=slope_eq h.range h.q ha h.A h₂ (fun e=>e.1.false)
  have hp:=slope_without_gap p h.range h.k hg (hl.trans ha'.1) ha'.2 hb.1
  have hn:=height_pos p h.range hl h₁.ne
  rw [height_zero p] at hf hr
  rw [←he] at hr
  linarith only [hf,hr,hw,mul_lt_mul_of_pos_left hp hn]
end Chambers.Skies.Median.Haven