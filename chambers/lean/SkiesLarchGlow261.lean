import SkiesLarchNest261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine Chart Wheel
open FourCycles.Confinement (ZeroTrace)
open FourCycles.Focus.General (mode D4 F6 order)
variable {m u:Plane} {M:Matrix2} {s c:ℝ} {g:Coeff} {w:Data}
def Glow (s:ℝ) (f:Coeff) (m:Plane):=∀ᶠ z:Coeff×Plane in 𝓝 (f,m),vel z.1 z.2=0→0<s*tr z.1 z.2→
    ∃G,Binest.Circle z.1 z.2 G
theorem fourth (h:Rest p) (hg:grade p=0) (hs:5<Focused.strength p):Glow 1 (model p) (vertex p):=by
  let f:=model p
  let m:=vertex p
  have hz:vel f m=0:=(evalu ..).symm.trans h.zero
  have ht:ZeroTrace (field f) m:=Hopf.zeroTrace ((Ascend.trace ..).symm.trans h.weak)
    (by rw [←field_det,model_field];exact h.positive)
  have he:Hopf.first f m=0:=by
    have hh:=h.first;rw [←h.grade,hg,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_pos h.freq_pos _).ne'
  have hd:D4 (mode (field f) m)=0:=by simpa [Hopf.first] using he
  have hh:Hopf.second f m<0:=by
    have hv:=h.second he (mul_pos_of_neg_of_neg (sub_neg.mpr hs) neg_one_lt_zero)
    simpa using hv
  let P:=FourCycles.Focus.General.order ht (F6 _ hd) hh.ne
  have hc:P.c<0:=mul_neg_of_pos_of_neg (by have:=ht.wpos;positivity) hh
  have hp:=FourCycles.Confinement.Hopf.larch_nest ht ((field_eval ..).trans hz) P hc
  filter_upwards [(Hopf.params.tendsto (f,m)).eventually hp] with z hh he hv
  simp only [FourCycles.Flow.field_coefficients,field_trace,field_eval] at hh
  obtain ⟨G,hG⟩:=hh he (by simpa using hv)
  exact ⟨G,hG.1,hG.2,he⟩
theorem Glow.frame (h:Pushes M u f g) (ha:Glow s g (act M m+u)):Glow s f m:=by
  let F:=fun z:Coeff×Plane=>(change M u z.1,act M z.2+u)
  have hc:Continuous F:=(change_cont continuous_const continuous_const continuous_fst (fun _=>h.nonsingular)).prodMk
    (by unfold act;fun_prop)
  have hk (r:Coeff):Pushes M u r (change M u r):=change_spec _ _ _ h.nonsingular
  have ht:=hc.tendsto (f,m)
  rw [show F (f,m)=(g,act M m+u) by unfold F;rw [(hk f).unique h]] at ht
  filter_upwards [ht.eventually ha] with z hr he hs
  obtain ⟨G,hG⟩:=hr ((frame_zeros (hk z.1) z.2).mpr he)
    (by change 0<s*tr (change M u z.1) (act M z.2+u);rwa [((hk z.1).eigenvalues _).1])
  have hh:=hG.push (hk z.1).inverse
  simp only [F,act_add,inv_act _ _ h.nonsingular,add_assoc,add_neg_cancel,add_zero] at hh
  exact ⟨_,hh⟩
theorem Glow.backward (h:Glow 1 (c • f) m) (hc:c<0):Glow (-1) f m:=by
  have ht:=(show Continuous (fun z:Coeff×Plane=>(c • z.1,z.2)) by fun_prop).tendsto (f,m)
  filter_upwards [ht.eventually h] with z hg he hs
  have hv:0<1*tr (c • z.1) z.2:=by rw [one_mul,smul_tr];exact mul_pos_of_neg_of_neg hc (by simpa using hs)
  obtain ⟨G,hG⟩:=hg ((TraceWall.origin_scale hc.ne).mpr he) hv
  let k:=(clockChange z.1 c hc.ne).symm
  exact ⟨_,k.periodic hG.orbit,FourCycles.Conjugacy.surrounds_map k.map hG.around,he⟩
theorem shines (h:v.Placed p w) (hg:grade p=0) (hs:5<Focused.strength p):Glow (-1) w.f w.q:=by
  obtain ⟨M,u,s,hs',he,hm⟩:=passage h
  have ht:=fourth (state h) hg hs
  rw [←hm] at ht
  exact (ht.frame he).backward hs'
end Chambers.Skies.Median.Haven.Larch