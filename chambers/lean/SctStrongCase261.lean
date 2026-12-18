import SctStrongStop261
import SctRowBounds261

/-! Reduction to a neutral contact at a strong
    signed sink, with a prescribed one-orbit side
    and without any saddle circuit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Chambers.Affine
variable {P : Base} {f : Coeff}

theorem shift_first (hz : P.z<0) (h : P.first=0) : ∀ᶠ t in 𝓝[>] (0:ℝ),(P.backShift t).first≠0:=by
  let a:=3*P.d-2*P.h+P.mass*P.z
  have he (t : ℝ) : (P.backShift t).first=t*(a+2*P.z*t):=by
    unfold first SecWeak.ell backShift op displace
    unfold first SecWeak.ell at h
    dsimp [a,mass,Base.a,b,d,Base.h,z] at *
    linear_combination h
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ),a+2*P.z*t≠0:=by
    rcases eq_or_ne a 0 with hh|hh
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hh,zero_add];exact mul_ne_zero (mul_ne_zero two_ne_zero hz.ne) (show 0<t from ht).ne'
    have hc : Continuous (fun t:ℝ=>a+2*P.z*t):=by fun_prop
    exact (hc.continuousAt.eventually_ne (by simpa using hh)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs,self_mem_nhdsWithin] with t ht hu
  rw [he];exact mul_ne_zero (show 0<t from hu).ne' ht

theorem backCarry.stop (h : P.backCarry f) (ho : (field f).cycles.encard=1) :
    negativeAccess f ∨ Nonempty (Menace.Touch f):=by
  have pass {P : Base} (h : P.backCarry f) (he : P.first≠0) :
      negativeAccess f ∨ Nonempty (Menace.Touch f):=by
    rcases le_or_gt (1/3) P.index with hp|hp
    · exact .inl (h.above hp ho)
    obtain ⟨v,hz,t,ht,hj,_⟩:=h
    exact Menace.stop v hz ht hj ho hp he
  rcases eq_or_ne P.first 0 with hp|hp
  swap;exact pass h hp
  obtain ⟨v,hz,t,ht,hj,he⟩:=h
  obtain ⟨u,hu,hv,ht,hj,he⟩:=((shift_first hz hp).and (enterBack v hz ht hj he)).exists
  exact pass ⟨hv,(P.shift_frames u).1.trans_lt hz,t,ht,hj,he⟩ hu

end Chambers.Sct.Base

namespace Chambers.Sct
open Chambers.Affine
theorem singles_touch {x : Row} (hx : x∈singles) :
    Base.negativeAccess (reflect x) ∨ Nonempty (Menace.Touch (reflect x)):=by
  rcases singles_low hx with h|⟨P,h,_,_⟩
  · exact .inl h
  obtain ⟨_,_,_,_,_,he⟩:=row_spec x hx.1
  exact h.stop (congrArg Prod.fst (he.trans hx.2))

def AllTouches := ∀ f,sizes f 0=(1,1) → Nonempty (Menace.Touch f) → Base.negativeAccess f
theorem AllTouches.singles (h : AllTouches) : SinglesReach:=by
  rintro f ho (he|⟨P,he,_,_⟩)
  · exact he.solves
  exact (he.stop (congrArg Prod.fst ho)).elim id (h _ ho)
end Chambers.Sct
