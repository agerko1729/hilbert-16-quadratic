import LagoonMarch261
import InletDemand261

/-! A simple weak repeller on the same side is clean throughout,
    independently of any prior chamber coverage. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Node.Elliptic (Related)
theorem Thin.conflict (h':Thin g) (h:Port g) (ht₀:0≤tr g 0)
    (ha : Advance g k) (hg : Guard k K)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Inside (bias g (2*t)) K) : False := by
  obtain ⟨t,ht,⟨hl,hs,hd,hn⟩,H,hH,hR,p,hp,hp',hv⟩ := (eventually_mem_nhdsWithin.and ((h').and hh)).exists
  rw [bias_spin] at hv
  have ht' : 0<tr (bias g t) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos ht₀ (mul_pos two_pos ht)
  exact hn (ha.conflict_tilt hg ht hH hR hp hp' hv h.rotor ht' hl hs hd)


theorem Thin.clean (h':Thin g) (h:Port g)
    (ht : tr g 0=0) (hp : Hopf.first g 0<0) : Hopf.Clean g 0 := by
  apply h.clean ht
  intro K hK
  apply h'.conflict h ht.ge ⟨fun _ => (wedge_fixed _).ge,fun _ h => h⟩ hK
  have hh := weak_birth h.rotor.base ht h.positive (t:=2) (by linarith only [hp])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  have hv := nearby (leading_of_good_infinity h.inf) h.simple h.positive
  filter_upwards [hh,(bias_limit g 2).eventually hv] with t hh hv
  obtain ⟨G,hG,hsub⟩ := hh
  have hb := periodic_guard (h.rotor.biased _) hv.2 hG.1.1.1 hG.1.2.2
  have hr := RegularRim.of_orbit hG.1.1.1
  obtain ⟨r,_,hq⟩ := hb.point (show ((1,0):Plane)≠0 by simp)
  exact ⟨_,hb,hr,_,hq.1,hsub hq.1,(hb.moving hq).resolve_right (hr _ hq)⟩


end Lagoon

namespace Sheet
open Lagoon
open Node.Elliptic (Related)
variable (a:Sheet)
def ash:=reverse (a.F 0)
def bears (f:Coeff):=Related f a.ash
def ashore:=localClass a.ash
def Ember:=a.Valid ∧ 0<a.u ∧ 0<a.sign
theorem camp:Continuous ash:=reverse_cont.comp (cont.comp (continuous_id.prodMk continuous_const))
theorem ash_mark:tr a.ash 0=0:=by rw [ash,reverse_tr,(a.mark 0).2.1,neg_zero]
theorem ash_level:a.ash 9=0:=by simp [ash,reverse,reflect,F]
variable {a b:Sheet}
theorem Valid.harbor (h:a.Valid) (hu:0<a.u):Port (a.F 0):=h.port hu (by linarith only [h.pos])
theorem Valid.thinner (h:a.Valid) (hu:0<a.u):Thin a.ash:=
  (h.harbor hu).flip.thin_sink ((h.harbor hu).detect (h.range 0) (h.shallow hu 0)) a.ash_level a.ash_mark.ge
theorem Valid.ashore (h:a.Valid) (hu:0<a.u) (hc:¬circuit a.ash):a.ashore:=
  (h.harbor hu).flip.local_sink ((h.harbor hu).detect (h.range 0) (h.shallow hu 0)) a.ash_level a.ash_mark.ge hc
theorem Ember.clean (h:a.Ember):Hopf.Clean a.ash 0:=
  (h.1.thinner h.2.1).clean (h.1.harbor h.2.1).flip a.ash_mark
    (by rw [ash,flip_first];exact neg_neg_of_pos (h.1.repels h.2.2))
theorem Ember.ashore (h:a.Ember):a.ashore:=h.1.ashore h.2.1 h.clean.nocircuit
theorem bears.travel {S:Set Sheet} (h:a.bears f) (hc:IsPreconnected S) (hh:∀x∈S,x.ashore)
    (ha:a∈S) (hb:b∈S):b.bears f:=by
  refine wall h (hc.image _ camp.continuousOn) ?_ (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  rintro _ ⟨x,hx,rfl⟩;exact hh _ hx
theorem bears.step (h:a.bears f) {L:ℝ→Sheet} (hc:Continuous L) (hh:∀u∈Icc s t,(L u).Ember)
    (hst:s≤t) (ha:L s=a) (hb:L t=b):b.bears f:=by
  apply h.travel (isPreconnected_Icc.image _ hc.continuousOn) _ ⟨s,⟨le_rfl,hst⟩,ha⟩ ⟨t,⟨hst,le_rfl⟩,hb⟩
  rintro _ ⟨u,hu,rfl⟩;exact (hh _ hu).ashore
theorem bears.join (h:a.bears f) (k:a.bears g) (hv:a.ashore):JoinedIn U f g:=Related.unique h k hv.1
end Sheet
end Chambers.Sct.Inlet
