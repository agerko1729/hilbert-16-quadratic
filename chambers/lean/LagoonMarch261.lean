import LagoonSink261
import LagoonSeal261

/-! A one-orbit field remains adjacent to the same chamber as the
    marked trace shrinks under horizontal shear. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Node.Elliptic (Related)
theorem advance (hs:0≤s) (hh:Shift g k s):Advance k g:=by
  constructor
  · intro p;rw [hh.forward];exact mul_nonneg hs (sq_nonneg _)
  intro p hp;rw [hh,hp];simp
theorem reversed (hh:Shift g k s):Shift (reverse g) (reverse k) (-s):=by
  intro p
  have hu (f:Coeff):vel (reverse f) p=flipY (-vel f (flipY p)):=by
    rw [reverse,vel,←flipY_twice p,reflect_hom,←vel,Node.neg_vel,flipY_twice]
  rw [hu,hu,hh];ext <;> simp [flipY];ring

theorem march {L:ℝ→Coeff} (ht:0≤t) (hl:Continuous L)
    (hd:∀s∈Icc 0 t,Landing (L s) ∧ Advance (L t) (L s))
    (hj:JoinedIn U f (L t)) (ho:(field f).cycles.encard=1):
    Related f (L 0) ∧ Moored (L 0):=by
  have h:=(hd _ (right_mem_Icc.mpr ht)).1
  have hu:=hj.target_mem
  have hn:=one_at hj h.toPort.only h.rotor.base ho
  have hr:=regular_forced hu h.rotor.base (hn.trans_ne one_ne_zero)
  have ha:Moored (L t):=
    ⟨h,fun he=>(regular_iff _).mp hu (.inr (.inr (.inr he))),Sct.trapped hr h.rotor h.positive⟩
  have hh:Related f (L t):=(Duet.Hyper.near_join hu).mono fun _ h _ _=>hj.trans h
  apply continue_path ha hh ho (isPreconnected_Icc.image _ hl.continuousOn)
    (mem_image_of_mem _ (right_mem_Icc.mpr ht)) (mem_image_of_mem _ (left_mem_Icc.mpr ht))
  rintro _ ⟨s,hs,rfl⟩;exact hd _ hs
theorem flip_first (f:Coeff):Hopf.first (reverse f) 0= -Hopf.first f 0:=by
  open FourCycles.Focus.General in
  have he:FourCycles.Confinement.freq (field (reverse f)) 0=FourCycles.Confinement.freq (field f) 0:=by
    unfold FourCycles.Confinement.freq
    rw [field_det,field_det,←flipY_zero,Hold.reverse_area,flipY_zero]
  simp only [Hopf.first,D4_formula,mode,poly,wave,back,FourCycles.Focus.General.frame,R,FourCycles.Focus.General.K,he]
  simp [original,field,reverse,reflect,FourCycles.Poly.dx];ring
end Lagoon
namespace Sheet.Valid
open Lagoon
open Node.Elliptic (Related)
variable {a:Sheet} (h:a.Valid)
include h
theorem sail (ht:0≤t) (hk:∀s∈Icc 0 t,Port (a.F s))
    (hj:JoinedIn U f (a.F t)) (ho:(field f).cycles.encard=1):
    Related f (a.F 0) ∧ Moored (a.F 0):=by
  apply march ht a.continuous _ hj ho
  intro s hs
  have hw:=hk s hs
  have hm:=hs.1.trans_eq (a.mark s).2.1.symm
  exact ⟨⟨hw,hm,hw.access hm (h.range _).sector⟩,advance (sub_nonneg.mpr hs.2) (a.shift s t)⟩
theorem dock (ht:t≤0) (hk:∀s∈Icc t 0,Port (a.F s) ∧ OpenShallow (a.F s))
    (hj:JoinedIn U f (reverse (a.F t))) (ho:(field f).cycles.encard=1):
    Related f (reverse (a.F 0)) ∧ Moored (reverse (a.F 0)):=by
  let L:=fun u:ℝ=>reverse (a.F (-u))
  have hc:Continuous L:=reverse_cont.comp (a.continuous.comp continuous_neg)
  have he:L (-t)=reverse (a.F t):=by simp [L]
  rw [←he] at hj
  rw [←show L 0=reverse (a.F 0) by simp [L]]
  apply march (neg_nonneg.mpr ht) hc _ hj ho
  intro s hs
  have hz:-s∈Icc t 0:=⟨by linarith only [hs.2],neg_nonpos.mpr hs.1⟩
  obtain ⟨hw,hh⟩:=hk _ hz
  rw [he]
  exact ⟨hw.sink (h.range _) hh ((a.mark _).2.1.trans_le hz.2),advance (neg_nonneg.mpr (sub_nonpos.mpr hz.1)) (Lagoon.reversed (a.shift (-s) t))⟩
end Sheet.Valid
end Chambers.Sct.Inlet
