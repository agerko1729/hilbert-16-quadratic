import SkiesCoastLevel261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} {s t:ℝ}
theorem route_m (w:Data) (t:ℝ):(route w t).m=eve w+t*rate w:=by
  unfold route eve atRate Data.skew Data.m Data.N;ring
theorem as_branch (h:Backing 1 s w):Branch (-1) s w:=⟨h.1,by linarith only [h.2.1],h.2.2⟩
theorem as_backing (h:Branch (-1) s w):Backing 1 s w:=⟨h.1,by linarith only [h.2.1],h.2.2⟩
def Through (w:Data):=∀t∈Ioc (0:ℝ) 1,(route w t).f∈U
theorem sink_route (h:Backing 1 (-1) w) (he:Level w):Through w:=by
  intro t ht
  rcases ht.2.eq_or_lt with rfl|hh
  · rw [route_full];exact h.1.reg
  apply secured (as_branch h) ⟨ht.1,hh⟩
  by_cases hm:(route w t).m=0
  · exact .inl (he.on hm)
  have hv:tr (route w t).f (route w t).q<0:=by
    rw [value h.1.h];exact mul_neg_of_pos_of_neg ht.1 (by linarith only [h.2.2])
  exact .inr (Tame.sink (at_roots h.1.h _) hv hm)
theorem source_route (h:Backing 1 1 w) (he:0≤eve w):Through w:=by
  intro t ht
  rcases ht.2.eq_or_lt with rfl|hh
  · rw [route_full];exact h.1.reg
  apply secured (as_branch h) ⟨ht.1,hh⟩
  have hp:0<tr w.f w.q:=by linarith only [h.2.2]
  have hr:0<rate w:=(mul_pos h.1.h.hC hp).trans_eq h.1.h.tq
  have hm:0<(route w t).m:=by rw [route_m];exact add_pos_of_nonneg_of_pos he (mul_pos ht.1 hr)
  have hv:0<tr (route w t).f (route w t).q:=by rw [value h.1.h];exact mul_pos ht.1 hp
  exact .inr (Tame.source (at_roots h.1.h _) hv hm)

variable (h:Backing 1 s w) (hg:Through w)
include h hg
theorem strong_lift (hx:t∈Ioc (0:ℝ) 1):Lifted s (route w t):=by
  have hv:=turns h.1.h (h.1.turns one_pos) ⟨hx.1.le,hx.2⟩
  have ht:0<s*tr (route w t).f (route w t).q:=by rw [value h.1.h,mul_left_comm];exact mul_pos hx.1 h.2.2
  have hr:(route w t).Roots:=at_roots h.1.h _
  exact raised hr hv (left_ne_zero_of_mul ht.ne') ht.le (fun he=>(right_ne_zero_of_mul ht.ne' he).elim)
    (nonneutral (hg _ hx)) (fun he=>(regular_iff _).mp (hg _ hx) (.inr (.inr (.inr he))))
theorem strong_join (ht:t∈Ioc (0:ℝ) 1):Hub 1 (route w t) ∧ JoinedIn U w.f (route w t).f:=by
  have hj:=Median.arc ht.2 (fun u _=>smooth w u) (fun u _=>at_roots h.1.h (u*rate w))
    (fun u hu=>strong_lift h hg ⟨ht.1.trans_le hu.1,hu.2⟩)
  rw [route_full] at hj
  have hh:=(Lane.joins hj (hg _ ht) h.1.reg).symm
  exact ⟨h.1.via (at_roots h.1.h _) (turns h.1.h (h.1.turns one_pos) ⟨ht.1.le,ht.2⟩) hh,hh⟩
theorem weak_join (hv:Lifted s (atRate w 0)):Lane s w (atRate w 0):=by
  have he (t:ℝ) (ht:t∈Icc (0:ℝ) 1):Lifted s (route w t):=by
    rcases ht.1.eq_or_lt with hh|hh
    · rw [←hh,route_nil];exact hv
    exact strong_lift h hg ⟨hh,ht.2⟩
  have hj:=Median.arc zero_le_one (fun u _=>smooth w u) (fun u _=>at_roots h.1.h (u*rate w)) he
  rw [route_full,route_nil] at hj
  exact hj.symm
end Chambers.Skies.Median.Coast