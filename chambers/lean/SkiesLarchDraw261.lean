import SkiesLarchSteer261
import AscendDuneArchPower261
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

open Chambers.Affine Trine
open FourCycles.Confinement (Signed ZeroTrace LyapOrder)
open FourCycles.Focus.General (mode D4 D6 F6 order)
variable {w:Data}
theorem second (h:Rest p) (hg:grade p=0) (hs:5<Focused.strength p):
    ∃J,Vale.Core p (vertex p) J:=by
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
  let P:=order ht (F6 _ hd) hh.ne
  have hc:P.c<0:=mul_neg_of_pos_of_neg (by have:=ht.wpos;positivity) hh
  obtain ⟨H⟩:=ht.sectionFlow
  let u:=fun x:ℝ=>((FourCycles.Flow.coefficients (field f),m),x)
  have ha:Continuous u:=by unfold u;fun_prop
  have hx:=((ha.tendsto 0).eventually (Signed.physical H)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have hy:=((ha.tendsto 0).eventually (FourCycles.Confinement.Hopf.hasRay H ht)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  have hr:∀ᶠr in 𝓝[>] (0:ℝ),HasRay p.field (vertex p) r ∧ δ p.field (vertex p) r<0:=by
    filter_upwards [FourCycles.Confinement.Hopf.outer_sign P ht H,hx,hy,self_mem_nhdsWithin] with r hv hd ha hp
    simp only [u,FourCycles.Flow.field_coefficients] at hd ha
    rw [←model_field]
    refine ⟨ha ((field_eval _ _).trans hz) hp,?_⟩
    change FourCycles.rayReturn (field f) m r-r<0
    rw [hd hp ((field_eval _ _).trans hz)]
    exact mul_neg_of_pos_of_neg hp (neg_of_mul_pos_left hv hc.le)
  obtain ⟨J,_,_,hj,_⟩:=Vale.down_range le_rfl zero_lt_one (by simp) hr
  exact ⟨J,hj⟩
theorem drawn (h:v.Placed p w) (hy:Vale.Core p (vertex p) y):Draw (-1) w.f w.q:=by
  obtain ⟨M,u,s,hs,he,hm⟩:=passage h
  have hr:=state h
  have ht:=Haven.draw hy ((evalu ..).symm.trans hr.zero) ((Ascend.trace ..).symm.trans hr.weak)
    (by rw [←field_det,model_field];exact hr.positive)
  rw [←hm] at ht
  exact (ht.frame he).backward hs
theorem positive (h:v.Placed p w) (ht:p.θ<0):0<w.m:=by
  obtain ⟨r,hr,he⟩:=h.coast.balance
  rw [h.coincide,show h.pole.σ=1 from rfl,neg_one_mul] at he
  exact neg_neg_iff_pos.mp (he ▸ mul_neg_of_neg_of_pos ht hr)
end Chambers.Skies.Median.Haven.Larch