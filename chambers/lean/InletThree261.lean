import InletLight261
import InletFloor261

/-! The signed double-source class is covered by three
    weak parameter regions. Exceptional traces and secant
    velocities are bypassed in the original chamber. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
open Jump.Shoal (Two)
theorem near_join {F : ℝ → Coeff} (hc : Continuous F) {b : ℝ} (h : F b ∈ U) :
    ∀ᶠ x in 𝓝 b, JoinedIn U (F b) (F x) := by
  obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.continuousAt.preimage_mem_nhds (open_U.mem_nhds h))
  filter_upwards [Ioo_mem_nhds hl hr] with t ht
  rcases le_total b t with he|he
  · exact Twin.interval hc he (fun _ hu => hs ⟨hl.trans_le hu.1,hu.2.trans_lt ht.2⟩)
  exact (Twin.interval hc he (fun _ hu => hs ⟨ht.1.trans_le hu.1,hu.2.trans_lt hr⟩)).symm
namespace Sheet
variable {a:Sheet}
theorem inclined (d t:ℝ):∀ᶠ s in 𝓝[<] t,d+s≠0:=by
  by_cases he:d+t=0
  · filter_upwards [self_mem_nhdsWithin] with s hs e
    change s<t at hs;linarith only [hs,he,e]
  exact ((continuous_const.add continuous_id).continuousAt.eventually_ne he).filter_mono nhdsWithin_le_nhds
theorem Alive.universal (h:a.Alive t) (v:a.Valid) (k:a.Inner) (hf:JoinedIn U f (a.F t)):Bay f ∨ Ridge f:=by
  have hh:=((a.continuous.tendsto t).prodMk_nhds tendsto_const_nhds).eventually
    (Capture.mark_constant h.2.1 (a.mark _).1)
  have hg:∀ᶠ s in 𝓝 t,a.Alive s ∧ JoinedIn U f (a.F s):=by
    filter_upwards [hh,near_join a.continuous h.2.1,isOpen_Ioo.eventually_mem h.1] with s hs hj hi
    exact ⟨⟨hi,hj.target_mem,(congrArg Prod.snd (hs (a.mark _).1)).trans h.2.2⟩,hf.trans hj⟩
  obtain ⟨s,⟨h,hf⟩,hs,hu,hv⟩:=((hg.filter_mono nhdsWithin_le_nhds).and ((inclined (a.σ 0) t).and
    ((inclined (a.atTrace a.u 0) t).and (inclined (a.atTrace a.v 0) t)))).exists
  exact h.changed v k hf (by unfold σ at *;intro he;apply hs;linarith only [he])
    (by simpa [atTrace] using hu) (by simpa [atTrace] using hv)
end Sheet
theorem three (h:Positive f) (hf:f∈U) (hs:Two f) (hz:vel f 0=0) (ht:0<tr f 0)
    (hd:tr f 0^2<4*det f 0) (hn:(sizes f 0).2=2):Sheet.Origin f ∨ Sheet.Bay f ∨ Sheet.Ridge f:=by
  obtain ⟨a,x,h,hx,he,hg,hc⟩:=Rectangle.normal h hz (by linarith only [sq_nonneg (tr f 0),hd]) hf hs
  have hi:x*tr f 0∈h.route.interval:=by
    change _∈Ioo 0 a.cap
    refine ⟨mul_pos hx ht,?_⟩
    have he':(x*tr f 0)^2<a.cap^2:=by
      rw [mul_pow,h.radius,he]
      linarith only [mul_lt_mul_of_pos_left hd (sq_pos_of_pos hx)]
    nlinarith only [he',h.size]
  have hn':(sizes (a.F (x*tr f 0)) 0).2=2:=(congrArg Prod.snd hc).symm.trans hn
  have ho:=Route.ok_of_count (L:=h.route) hi hg.target_mem hn'
  have ha:a.Carries f:=⟨h,(ho.chosen hg.target_mem).prepend hg⟩
  rcases ha.split_or_inner with hs|hs
  · exact .inl (ha.split_origin hs)
  exact .inr (Sheet.Alive.universal ⟨hi,hg.target_mem,hn'⟩ h hs.1 hg)
end Chambers.Sct.Inlet
