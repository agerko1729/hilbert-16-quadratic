import LagoonTwilight261
import InletThree261

/-! No exceptional first coefficient is needed at the positive
    trace endpoint. Openness rules out zero by a one-sided lift. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet}
theorem Valid.dusk (h:a.Valid) (hu:0<a.u) (ht:0≤t) (hp:t^2<4*a.Δ)
    (hj:JoinedIn U f (a.F t)) (ho:(field f).cycles.encard=1):Dusk f:=by
  obtain ⟨hf,hm,hi,hs⟩:=h.source hu ht hp hj ho
  have hh (u:ℝ) (L:ℝ→Sheet) (hc:Continuous L) (he:L u=a):∀ᶠ x in 𝓝 u,(L x).sign≤0:=by
    have hv:Tendsto L (𝓝 u) (𝓝 a):=he ▸ hc.tendsto u
    have hk:Continuous (fun x=>(L x).F t):=cont.comp (hc.prodMk continuous_const)
    have hl:Continuous (fun a:Sheet=>4*a.Δ):=by fun_prop
    filter_upwards [hv.eventually (valid_near h),hv.eventually hi.near,
      hv.eventually (hl.continuousAt.eventually_const_lt hp),near_join hk (he.symm ▸ hj.target_mem)]
      with x hx hv hl hs
    rw [he] at hs
    exact (hx.source hv.1 ht hl (hj.trans hs) ho).2.2.2
  have hz:a.sign<0:=by
    by_contra! he
    rcases le_or_gt 0 (a.σ 0) with hk|hk
    · have hv:a.Frame:=⟨h.1,hi,hk⟩
      obtain ⟨x,hx,hy⟩:=((show ∀ᶠ x in 𝓝[>] a.w,a.w<x from self_mem_nhdsWithin).and
        ((hh _ a.level (by unfold level;fun_prop) rfl).filter_mono nhdsWithin_le_nhds)).exists
      exact (he.trans_lt ((hv.level x).climb (hi.2.2.trans h.sorted.2.1) hx)).not_ge hy
    have hv:=hi.blaze h hk he
    obtain ⟨x,⟨hx,hk⟩,hy⟩:=((show ∀ᶠ x in 𝓝[>] a.u,x∈Ioo a.u 1 from Ioo_mem_nhdsGT hi.2.1).and
      ((hh _ a.place (by unfold place;fun_prop) rfl).filter_mono nhdsWithin_le_nhds)).exists
    exact (he.trans_lt ((hv.1.place x).down hv.2.1.le hx hk)).not_ge hy
  have ha:a.clear:=⟨h,hi,hm.clean hf ho (a.mark _).2.1 (h.attracts hz),hz⟩
  exact ha.dusk (hf.approaches ha.ready)
end Sheet
end Chambers.Sct.Inlet
