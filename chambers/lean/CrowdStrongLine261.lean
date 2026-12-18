import CrowdLanded261
import CrowdBeach261

/-! An active strong source on the invariant-axis wall
forces positive tilt by one-sided perturbation. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
open Offset (Raw)
variable {f g : Coeff} {p : Raw} {m s : Plane} {a b : ℝ}

theorem warm_persists (hf : f∈U) (hm : Tests.At f m) (ht : 0<tr f m) (hy : 0<m.2) :
    ∀ᶠ g in 𝓝 f,∃v,Tests.At g v ∧ 0<tr g v ∧ 0<v.2 := by
  obtain ⟨G,hG,hu⟩ := hm.showUp.resolve_left (fun he=>ht.ne' ((field_trace _ _).symm.trans he))
  have hc : occupied f m := ⟨G,Return.orbit_isolated (nonneutral hf) hG,(field_eval _ _).trans hm.zero,hu⟩
  obtain ⟨w,hw⟩ := Zeros.branch_exists hm.zero hm.det.ne'
  have hh := (continuousAt_id.prodMk hw.continuous).tendsto
  rw [hw.start] at hh
  have ha := hw.continuous.snd.tendsto
  rw [hw.start] at ha
  filter_upwards [hw.solves,hh.eventually (Capture.mark_constant hf hm.zero),
    hh.eventually (Zeros.tr_continuous.continuousAt.eventually_const_lt ht),ha.eventually (Ioi_mem_nhds hy)] with g hz hn ht hy
  have hv : sizes g (w g)=sizes f m := hn hz
  exact ⟨w g,station (occupied_iff.mpr (by rw [hv];exact occupied_iff.mp hc)),ht,hy⟩

theorem Model.tilt_pos (h : Model p) (hf : p.make∈U) (hu : Full p.make)
    (hg : p.g=0) (ha : Tests.At p.make m) (ht : 0<tr p.make m) (hy : 0<m.2) : 0<p.B := by
  have hb := line_nonzero hg ha hy ht.ne'
  let R := fun v : ℝ=>{p with g:=v}
  have hc : Continuous (fun v=>(R v).make) := by unfold R Raw.make;fun_prop
  have he : R 0=p := by unfold R;rw [←hg]
  have hh := hc.tendsto 0
  rw [he] at hh
  have hp := (hh.eventually ((hu.near h.inf (simple_of_mem hf)).and (warm_persists hf ha ht hy))).filter_mono
    (nhdsWithin_le_nhds (s:=Iio (0:ℝ)))
  obtain ⟨v,hv,hF,z,hz,ht,hy⟩ := (eventually_mem_nhdsWithin.and hp).exists
  have ho : Model (R v) := ⟨h.lo,h.hi,h.gap⟩
  exact (show 0≤p.B from reversed_tilt (p:=R v) ho hv hF hz hy ht).lt_of_ne' hb

theorem Model.aligned (h : Model p) (hf : p.make∈U) (hu : Full p.make)
    (ha : Tests.At p.make m) (ht : 0<tr p.make m) (hy : 0<m.2)
    (hs : vel p.make s=0) (hk : det p.make s<0) (hz : s.2=0) :
    ∃u,Ground p s.1 u m.2 := by
  have hg : p.g=0 := by simpa [Offset.Raw.make,hz] using ((rectangular _).xy hs).symm
  have hb := h.tilt_pos hf hu hg ha ht hy
  obtain ⟨y,hw,he⟩ := line_damping hg ha hy
  have hd : p.d<0 := by linarith only [he,mul_pos hb hw]
  have hx : 0<s.1 := by
    by_contra! hv
    simp [det,Raw.make,hz] at hk
    linarith only [hk,mul_nonneg_of_nonpos_of_nonpos hd.le hv,mul_nonneg h.lo.le (sq_nonneg s.1)]
  have he : s=(s.1,0) := Prod.ext rfl hz
  exact h.ground hg (he ▸ hs) (he ▸ hk) hx ha.zero hy ht

theorem Shoots.landed (h : Shoots f a b s) (hy : depth a f s=0) (ht : 0<tr f 0) : Landed f := by
  have hv := h.align hy ht.ne'
  have hj := h.toTurnBase.push.joined h.toTurnBase.direct hv
  obtain ⟨u,hu⟩ := h.toTurnBase.model.aligned hj.target_mem (h.full.push h.toTurnBase.push)
    h.here (ht.trans_eq h.value.symm) h.high h.moves h.index hy
  exact ⟨_,_,_,_,hu,hj⟩

theorem Landed.joins (h : Landed f) (k : Landed g) : JoinedIn U f g := by
  obtain ⟨p,_,_,_,h,hj⟩ := h
  obtain ⟨r,_,_,_,k,hk⟩ := k
  exact hj.trans ((Beach.joins h k).trans hk.symm)
end Chambers.Fence.Crowd
