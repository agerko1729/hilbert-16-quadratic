import LagoonInversion261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Keel
variable (X J:Keel)
def speed(t:ℝ):=
  J.d+J.z*(X.κ-3*X.B+X.d*X.z-X.z^2)+(X.z+t*J.z)*(J.κ-3*J.B+J.d*X.z+X.d*J.z-2*X.z*J.z+t*(J.d-J.z)*J.z)
def slope(t:ℝ):Base:=(((J.κ-2*J.B,J.B),(X.speed J t,J.d)),0)
abbrev Step:=Keel × Keel × ℝ
theorem slide(t:ℝ):(X+t • J).base=X.base+t • X.slope J t:=by
  ext <;>simp [base,A,C,κ,B,z,d,slope,speed] <;>ring
theorem csl:Continuous (fun Y:Step=>Y.1.slope Y.2.1 Y.2.2):=by unfold slope speed;fun_prop
theorem cadd:Continuous (fun Y:Step=>Y.1+Y.2.2 • Y.2.1):=by fun_prop
variable {X J} {b:Bool} {B':Plane} {l:ℝ}
def Pilot (X J:Keel):=∃ B' l,Hold.Pass X.base B' l ∧ X.slope J 0=Hold.E B'
def Route (X:Keel) (b:Bool):=X.Valid b ∧ X.base.first<0
theorem Route.near (h:X.Route b):∀ᶠ Y in 𝓝 X,Y.Route b:=h.1.near.and (cfirst.continuousAt.eventually_lt_const h.2)
theorem Pilot.advance (h:Pilot X J) (hx:X.Route b) (ho:(field f).cycles.encard=1):
    ∀ᶠ w:Step in 𝓝 (X,J,0),w.1.dark b f → 0≤w.2.2 →
      (w.1+w.2.2 • w.2.1).Route b ∧ ((w.1+w.2.2 • w.2.1).decode b).sheet.ashore:=by
  obtain ⟨B,l,hp,he⟩:=h
  have hc:Tendsto (fun w:Step=>(w.1.base,w.1.slope w.2.1 w.2.2,w.2.2)) (𝓝 (X,J,0)) (𝓝 (X.base,Hold.E B,0)):=by
    rw [←he]
    exact ((cbase.comp continuous_fst).prodMk (csl.prodMk continuous_snd.snd)).tendsto (X,J,0)
  have hv:Tendsto (fun w:Step=>w.1+w.2.2 • w.2.1) (𝓝 (X,J,0)) (𝓝 X):=by simpa using cadd.tendsto (X,J,0)
  filter_upwards [hc.eventually ((hx.1.air hx.2).sector_capture hp),hv.eventually hx.near] with w he hy hw ht
  refine ⟨hy,?_⟩
  rcases ht.eq_or_lt with ht|ht
  · simpa only [←ht,zero_smul,add_zero] using hw.2.2.1
  have hh:=he ht (hw.1.base_eq ▸ hw.1.2.1.sectorial) (hw.guard ho)
  change Hold.crossing (w.1.base+w.2.2 • w.1.slope w.2.1 w.2.2) at hh
  rw [←slide,←hy.1.base_eq] at hh
  exact hy.1.2.1.secure hh.1
theorem Pilot.connect (h:Pilot X J) (hx:X.Route b) (ho:(field f).cycles.encard=1):
    ∀ᶠ w:Step in 𝓝 (X,J,0),w.1.dark b f → 0<w.2.2 →(w.1+w.2.2 • w.2.1).dark b f:=by
  let P:=fun w:Step×ℝ=>(w.1.1,w.1.2.1,w.2*w.1.2.2)
  have cp:Continuous P:=by unfold P;fun_prop
  have hm:∀ᶠ w:Step in 𝓝 (X,J,0),∀s∈Icc (0:ℝ) 1,w.1.dark b f → 0≤s*w.2.2 →
      (w.1+(s*w.2.2) • w.2.1).Route b ∧ ((w.1+(s*w.2.2) • w.2.1).decode b).sheet.ashore:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht:P ((X,J,0),t)=(X,J,0):=by simp [P]
    have hu:=cp.tendsto ((X,J,0),t)
    rw [ht] at hu
    exact hu.eventually (h.advance hx ho)
  filter_upwards [hm] with w hw hy ht
  let F:=fun s:ℝ=>w.1+(s*w.2.2) • w.2.1
  let L:=fun s:ℝ=>((F s).decode b).sheet
  have hs:∀s∈Icc (0:ℝ) 1,(F s).Route b ∧ (L s).ashore:=fun s hh=>hw s hh hy (mul_nonneg hh.1 ht.le)
  have hz:F 0=w.1:=by simp [F]
  have hu:F 1=w.1+w.2.2 • w.2.1:=by simp [F]
  have hc:Continuous F:=by unfold F;fun_prop
  have hl:ContinuousOn L (Icc 0 1):=fun s h=>
    (Tank.csh.continuousAt.comp (((hs s h).1.1.1.cont b).comp hc.continuousAt)).continuousWithinAt
  have hf:(L 0).bears f:=by unfold L;rw [hz];exact hy.2.2.2
  rw [←hu]
  obtain ⟨hr,ha⟩:=hs _ (right_mem_Icc.mpr zero_le_one)
  refine ⟨hr.1,hr.2,ha,hf.travel (isPreconnected_Icc.image _ hl) ?_
    (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)) (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))⟩
  rintro _ ⟨s,hh,rfl⟩;exact (hs _ hh).2
def fringe (X:Keel) (b:Bool) (f:Coeff):=∃ᶠ Y in 𝓝 X,Y.dark b f
theorem Pilot.depart (h:Pilot X J) (hx:X.Route b) (ho:(field f).cycles.encard=1) (hw:X.fringe b f):
    ∀ᶠ w:Keel×ℝ in 𝓝 (J,0),0<w.2 → (X+w.2 • w.1).dark b f:=by
  obtain ⟨T,hT,hopen,ht₀⟩:=mem_nhds_iff.mp (h.connect hx ho)
  have hc:Continuous (fun w:Keel×ℝ=>(X,w)):=continuous_const.prodMk continuous_id
  filter_upwards [(hc.tendsto (J,0)).eventually (hopen.eventually_mem ht₀)] with w he ht
  let F:=fun Y:Keel=>(Y,w.2⁻¹ • ((X+w.2 • w.1)-Y),w.2)
  have hf:Continuous F:=by unfold F;fun_prop
  have h₀:F X=(X,w):=by simp [F,ht.ne']
  obtain ⟨Y,hy,hk⟩:=(hw.and_eventually ((hf.tendsto X).eventually (hopen.eventually_mem (h₀.symm ▸ he)))).exists
  simpa [F,ht.ne'] using hT hk hy ht
theorem Pilot.arc (h:Pilot X J) (hx:X.Route b) (ho:(field f).cycles.encard=1) (hw:X.fringe b f)
    {L:ℝ→Keel} (hz:L 0=X) (hl:HasDerivAt L J 0):∀ᶠ t in 𝓝[>] (0:ℝ),(L t).dark b f:=by
  have hd:=hl.tendsto_slope_zero_right
  simp only [zero_add,hz] at hd
  filter_upwards [(hd.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually (h.depart hx ho hw),self_mem_nhdsWithin] with t hh ht
  have he:0<t:=ht
  simpa [he.ne'] using hh ht
end Lagoon.Keel
end Chambers.Sct.Inlet
