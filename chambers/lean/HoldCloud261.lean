import HoldRange261
import StrandMarch261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Wheel Cut
variable {P:Base} {K:Set Plane} {p:Plane}
def loops : Set (Base×Plane):={z|Sectorial z.1 ∧ ∃K,Guard z.1.W K ∧ z.2∈rim K}
def sky (P:Base):Set Plane:=(fun p=>(P,p)) ⁻¹' closure loops
def parted (P:Base):=∀p,cone P p → vel P.W p=0 → p=0 ∨ p=(1,0)
theorem parts {r:ℝ} (h:Rich.Box P r) : parted P := by
  intro p hp hz
  apply Rich.axis_zero hz
  by_contra he
  exact (h.far hz he).not_ge (hp.weak h.center.1 h.center.2)
theorem sky_closed : IsClosed (sky P):=isClosed_closure.preimage (continuous_const.prodMk continuous_id)
theorem sky_angle (hp:p∈sky P):cone P p:=
  (closure_minimal (show loops⊆{z:Base×Plane|cone z.1 z.2} from by
    rintro z ⟨h,K,hg,hp⟩;exact h.cone hg (Guard.rim_closure hp)) closedCone) hp
theorem sky_clear (h:P.first<0) : 0∉sky P := by
  intro hm
  have he:∃ᶠ z:Base×Plane in 𝓝 (P,0),z∈loops:=mem_closure_iff_frequently.mp hm
  obtain ⟨z,⟨_,K,hg,hq⟩,he⟩:=(he.and_eventually (Rich.Energy.safeRim h)).exists
  exact he K hg hq
theorem sky_compact (h:0<leadResultant P.W) : IsCompact (sky P) := by
  obtain ⟨B,hb,hh⟩:=confines h
  apply hb.of_isClosed_subset sky_closed
  intro p hp
  by_contra he
  have hv:∃ᶠ z:Base×Plane in 𝓝 (P,p),z∈loops:=mem_closure_iff_frequently.mp hp
  obtain ⟨z,⟨_,K,hg,hq⟩,hz,hn⟩:=(hv.and_eventually (((continuous_fst.tendsto (P,p)).eventually hh).and
    ((continuous_snd.tendsto (P,p)).eventually (hb.isClosed.isOpen_compl.eventually_mem he)))).exists
  exact hn (hz K hg (Guard.rim_closure hq))
open Strand.March
def travel (t:ℝ) (z:Base×Plane) := go z.1.W z.2 t
theorem continuous_travel (t:ℝ):Continuous (travel t):=by
  have h:Continuous (fun z:Base×Plane=>((z.1.W,z.2),t)):=
    (((Base.contW.comp continuous_fst).prodMk continuous_snd).prodMk continuous_const)
  have hf:=Strand.March.regular.comp h
  unfold travel
  simpa only [Function.comp_def] using hf
theorem march_rim {f:Coeff} (hg:Guard f K) (hk:p∈rim K) (t:ℝ):go f p t∈rim K:=by
  by_cases he:vel f p=0
  · simpa [go,Strand.March.fixed he] using hk
  have hv:affine (drive f p 0)∈rim K:=by simpa using hk
  exact hg.rim_invariant (Strand.March.moving he) (positive f p 0) hv t
theorem chase (t:ℝ):IsClosed {z:Base×Plane|0≤spin z.1.W (travel t z)}:=by
  have h:Continuous (fun z:Coeff×Plane=>spin z.1 z.2):=by unfold spin vel hom Affine.wedge;fun_prop
  have hv:Continuous (fun z:Base×Plane=>(z.1.W,travel t z)):=
    (Base.contW.comp continuous_fst).prodMk (continuous_travel t)
  have hj:=h.comp hv
  simp only [Function.comp_def] at hj
  exact isClosed_le continuous_const hj
theorem sky_track (hp:p∈sky P) (t:ℝ): 0≤spin P.W (go P.W p t):=by
  have hh: loops⊆{z:Base×Plane|0≤spin z.1.W (travel t z)}:=by
    rintro z ⟨_,K,hg,hk⟩
    change 0≤spin z.1.W (go z.1.W z.2 t)
    exact hg.nonneg (march_rim hg hk t)
  have hm := closure_minimal hh (chase t) (show (P,p)∈closure loops from hp)
  simpa only [Set.mem_ofPred_eq,travel] using hm
theorem sky_spin (hp:p∈sky P) (hh:parted P) (hn:p≠0) (hs:p≠(1,0)): 0<spin P.W p := by
  have hv:vel P.W p≠0:=fun e=>(hh _ (sky_angle hp) e).elim hn hs
  have h₀:0≤spin P.W p:=by simpa using sky_track hp 0
  rcases h₀.eq_or_lt with he|he
  swap;exact he
  obtain ⟨k,hk⟩:=Equator.proportional hn he.symm
  have hn':k≠0:=by rintro rfl;simp [hk] at hv
  let z:=drive P.W p
  have hr:Rotor P.W:=SecWeak.rotor ..
  have hx:affine (z 0)=p:=Strand.March.zero _ _
  have hw:0<(z 0).2:=positive _ _ _
  have hb:=spin_d hr (show Trajectory P.W z from Strand.March.moving hv) hw (by rw [hx,←he]) (s:=k) (by rwa [hx])
  have hm:IsLocalMin (fun t=>spin P.W (affine (z t))) 0:=by
    apply Eventually.of_forall
    intro t;dsimp only; rw [hx,←he];exact sky_track hp t
  have hu:=hm.hasDerivAt_eq_zero hb
  rw [neg_eq_zero,hx] at hu
  exact ((mul_ne_zero (mul_ne_zero hw.ne' hn') (hr.rot p hn).ne') hu).elim
end Chambers.Sct.Hold