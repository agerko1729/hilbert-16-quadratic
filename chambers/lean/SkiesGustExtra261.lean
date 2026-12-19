import SkiesGustHeated261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Tide
open Chambers.Affine Trine Wheel
variable {p C s h z u:ℝ} {x y:Box}
open Gust
variable {w:Data} {f:Coeff}
theorem sink_wakes (hh:Candidate (-1) w) (hm:eve w<0) (he:ell w<0):Wake (atRate w 0):=by
  have h:=hh.1.h
  let p:=w.k-1
  let x:=point w
  let s:=rate w/w.C^2
  have hx:Base p x:=base h
  have h₁:data p w.C x=atRate w 0:=represents h
  have h₂:F p w.C x s=w:=sample h
  have h₃:ell (data p w.C x)<0:=by rw [h₁];exact he
  have h₄:(data p w.C x).m<0:=by rw [h₁];exact hm
  have hu:test (data p w.C x)<0:=by rw [h₁];exact hh.1.hu
  have hs:s<0:=div_neg_of_neg_of_pos (by simpa using hh.2) (sq_pos_of_pos h.hC)
  have hn:¬Void (data p w.C x):=by
    intro hv
    have hw:Clear p w.C x:=by
      have hz:=unburdened (hx.roots h.hC) (hx.weak h.hC) hu hv (mul_pos_of_neg_of_neg h₃ h₄)
      change Hopf.Clean _ (mark w.C)
      rw [←at_mark p w.C x 0];exact hz
    have ha:L p x<0:=by
      rw [coeff (hx.roots h.hC),hx.idL h.hC] at h₃
      exact neg_of_mul_neg_right h₃ (mul_pos h.hC (span_pos (hx.roots h.hC))).le
    have hy:∀ᶠu in 𝓝[<] (0:ℝ),u∈Ioo s 0:=Ioo_mem_nhdsLT hs
    obtain ⟨u,hu,_,_,hn⟩:=(hy.and (Wave.no_detune h.hC hx ha hw)).exists
    have hv:rate w≤w.C^2*u:=by
      rw [mul_comm];exact ((div_lt_iff₀ (sq_pos_of_pos h.hC)).mp hu.1).le
    obtain ⟨G,hG⟩:=Wake.recedes h (has_wake hh.1) ⟨hv,mul_neg_of_pos_of_neg (sq_pos_of_pos h.hC) hu.2⟩
    rw [F,h₁,reset] at hn
    exact hn _ hG.orbit
  rw [h₁,Void] at hn
  push Not at hn
  obtain ⟨G,hG⟩:=hn
  have hf:=at_roots h 0
  exact ⟨G,hG,wraps hf (weak_turn hf (at_weak h)) _ hG,hf.zn.2.1⟩
def Extra (w:Data):=w.Roots ∧ Weak w ∧ test w<0 ∧ ell w<0 ∧ w.m<0 ∧ Wake w
theorem sink_ext (h:Backing 2 (-1) w):Basis (-1) w.f ∨ ∃z,Extra z ∧ Holds (-1) z w.f:=by
  obtain ⟨v,hv,h₀,he,hj⟩:=prepare (e:=false) (sink_active h)
  have hm:eve v<0:=by simpa [dir] using h₀
  have hh:Holds (-1) v w.f:=hv.holds.prepend hj
  rcases he.lt_or_gt with ht|ht
  · exact .inr ⟨_,⟨at_roots hv.1.h 0,at_weak hv.1.h,hv.1.hu,ht,hm,sink_wakes hv hm ht⟩,
      (Holds.rate_iff _ _).mpr hh⟩
  exact .inl ((Gust.middle hv.1.h hv.1.hu (mul_neg_of_neg_of_pos neg_one_lt_zero ht) h₀.le).mp hh)
end Chambers.Skies.Median.Coast.Wave.Tide