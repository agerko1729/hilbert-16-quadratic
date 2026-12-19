import ReefPulse261
import ReefStable261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Lens
open RootsChart
open FourCycles.Focus.General (mode D4 D6 F4 F6)
theorem jets (h:Home z) (ha:Away z) (H:Guide z):∀ᶠ b in 𝓝 ((z,0):Beam),
    (∀ i<2,coeff i (fun r=>gap H ((b,r),0))=0) ∧
    Pulse (gap H) (b,0)=Hopf.pref (eye (enter b 0)) 2*Hopf.first (G (enter b 0)) mark/8:=by
  have ht:Tendsto (fun b:Beam=>enter b 0) (𝓝 (z,0)) (𝓝 (axis z)):=by
    exact (show Continuous (fun b:Beam=>enter b 0) by unfold enter;fun_prop).tendsto _
  have hh:Tendsto eye (𝓝 (axis z)) (𝓝 (G (axis z),mark)):=(eyeC h).continuousAt
  filter_upwards [ht.eventually h.stable,(hh.comp ht).eventually (Hopf.jet_form H),
    (continuousAt_fst (p:=((z,0):Beam))).eventually ha.stable] with b hb hx hc
  let w:=enter b 0
  simp only [Function.comp_apply,show enter b 0=w from rfl] at hx ⊢
  let q:=mode (field (G w)) mark
  have he:ZeroTrace (field (G w)) mark:=hb.flat rfl
  have hd (i:ℕ):coeff i (fun r=>gap H ((b,r),0))=Hopf.jet H (eye w) i:=rfl
  rw [W_coeff,hd]
  by_cases hs:D4 q=0
  · have hg:Hopf.first (G w) mark=0:=mul_eq_zero_of_right _ hs
    have hq:=hx _ _ _ (F6 q hs) (hb.nth hc rfl hg) (starts w) he
    constructor
    · intro j hj;rw [hd,hq j (by omega),zero_pow (by omega),zero_mul]
    rw [hq 2 (by decide),zero_pow (by decide),zero_mul,hg,mul_zero,zero_div]
  have hq:=hx _ _ _ (F4 q) hs (starts w) he
  constructor
  · intro j hj;rw [hd,hq j (by omega),zero_pow (by omega),zero_mul]
  rw [hq 2 (by decide)]
  change 0^0*(Hopf.pref (eye w) 2*D4 q)=Hopf.pref (eye w) 2*(8*D4 q)/8
  ring
theorem formula (h:Home z) (ha:Away z) (H:Guide z):∀ᶠ a in 𝓝 (center z),
    0<factorT (gap H) a ∧ (0<a.1.2 → D (field (G (read a))) mark a.1.2=
      a.1.2*factorT (gap H) a*(a.2+a.1.2^2*pitch (gap H) a)):=by
  filter_upwards [factor ((jets h ha H).mono fun _ hx=>hx.1),phys h H,
    (M_smooth (smooth h H) 1).continuousAt.eventually_const_lt (riseT h H)] with a hd he hp
  refine ⟨hp,fun hr=>?_⟩
  rw [(he hr).2,hd,pitch]
  field_simp
theorem base (h:Home z) (ha:Away z) (H:Guide z):pitch (gap H) (center z)=0:=by
  have ht:Pulse (gap H) ((z,0),0)=Hopf.pref (eye (axis z)) 2*Hopf.first (G (axis z)) mark/8:=
    (jets h ha H).self_of_nhds.2
  rw [h.zeroth,mul_zero,zero_div] at ht
  unfold pitch
  rw [show (center z).1=((z,0),0) from rfl,ht,zero_div]
end Lens
end Chambers.Rock.Reef