import LagoonPort261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Node.Elliptic (Trap Related)
open Fence.Crowd (Only)
def Thin (g:Coeff):=∀ᶠ t in 𝓝[>] (0:ℝ),LeadingRegular (bias g t) ∧ SimpleZeros (bias g t) ∧
  0<det (bias g t) 0 ∧ ∃ᶠ v in 𝓝 (0:Plane),noPair (tilt (bias g t) v)
def Access (g:Coeff):=¬circuit g → Trap g → localClass g ∧
  ∀f,Related f g → (field f).cycles.encard=1 → Thin g

theorem one_at (h:JoinedIn U f g) (hs:Only g 0) (hz:vel g 0=0)
    (ho:(field f).cycles.encard=1):(sizes g 0).2=1:=by
  have he := mk_eq_of_joined h.joined_subtype
  have ht : (sphereOrbits f).encard = (sphereOrbits g).encard :=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  rw [sphere_count_eq (nonneutral h.source_mem),sphere_count_eq (nonneutral h.target_mem),ho] at ht
  have he : (field g).cycles=(field g).nest 0 := by
    ext G;exact ⟨fun h => ⟨h,(field_eval _ _).trans hz,hs.around _ h.1⟩,fun h => h.1⟩
  rw [he] at ht;exact ht.symm

theorem Port.access (h:Port g) (htrace:0≤tr g 0) (hsector:Sector g):Access g:=by
  intro hc hb
  have hw:=h.traced hc hb
  refine ⟨hw.localClass h.rotor.base htrace h.inf hsector,?_⟩
  intro f hf ho
  have he:=hf.and (hw.and h.uniform)
  have hv:Tendsto (bias g) (𝓝[>] (0:ℝ)) (𝓝 g):=by simpa only [one_mul] using bias_limit g 1
  filter_upwards [self_mem_nhdsWithin,hv.eventually (eventually_eventually_nhds.mpr he),
    hv.eventually (hsector.near h.inf),hv.eventually (nearby h.hl h.simple h.positive),hv.eventually (Zeros.simple_persists h.hl h.simple)] with t ht he hs hd hz
  have hr:=h.rotor.biased t
  have ha:0<tr (bias g t) 0:=by rw [bias_tr];exact add_pos_of_nonneg_of_pos htrace (mul_pos two_pos ht)
  refine ⟨leading_of_good_infinity hs.infty.1,hz,hd.2,?_⟩
  have hm:Tendsto (tilt (bias g t)) (𝓝 0) (𝓝 (bias g t)):=by
    simpa only [tilt_base] using (tilt_cont (bias g t)).tendsto 0
  apply ((hs.dense hs.infty.1).and_eventually (hm.eventually he)).mono
  rintro v ⟨hk,hf,hb,hc⟩
  have he:=(hr.tilted v).base
  have hplus:tilt (bias g t) v ∈ Hopf.plus:=⟨he,(tilt_trace _ _).symm ▸ ha⟩
  have hv:=(hb hplus).assess hk
  exact (noPair_near hv he (one_at (hf hplus hv) (hc he) he ho).le).self_of_nhds he

structure Landing (g:Coeff) : Prop extends Port g where
  trace:0≤tr g 0
  useAccess:Access g
structure Moored (g:Coeff) : Prop extends Landing g where
  safe:¬circuit g
  trap:Trap g
theorem Moored.localClass (h:Moored g):localClass g:=(h.useAccess h.safe h.trap).1
theorem Moored.thin (h:Moored g) (hf:Related f g) (ho:(field f).cycles.encard=1):Thin g:=
  (h.useAccess h.safe h.trap).2 f hf ho

end Lagoon
end Chambers.Sct.Inlet
