import DuplexPort261
import DuplexCover261

/-! Extracting the normalized sink pair from a full
one-direction chamber, with the compulsory orientation. -/
open Set
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Offset (Raw)
open Two (model asRaw Bay σ Below spec)
open Chambers.Affine
variable {p : Params} {m n : Plane} {r : Raw}

theorem negative (h : Bay p) (hz : ∀m,p.field.eval m=0 → m.2<0 → p.field.trace m<0) : Below p := by
  have hq := h.q
  have ha := h.A
  have ht := h.t
  have h₀ : 0<Two.quartic p 0 := by simp [Two.quartic];positivity
  have hc : Continuous (Two.quartic p) := by unfold Two.quartic;fun_prop
  intro x hx
  by_contra! hh
  have h₁ : Two.quartic p x≤0 := by rw [Two.value hx.2.ne];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hx.2.le hc.continuousOn ⟨h₁,h₀.le⟩
  have hu := hy.2.lt_of_ne (fun e => h₀.ne' (e ▸ he))
  rw [Two.value hu.ne] at he
  have hf := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hu.ne)
  have hd : p.field.eval (p.xNull y,y)=0 := by rw [p.field_nullcline hu.ne,hf];rfl
  have ho := hz (p.xNull y,y) hd hu
  rw [p.trace_nullcline hu.ne h.range.2.2.2,Params.h] at ho
  exact ho.not_ge (div_nonneg_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu.trans ha).le) (by linarith only [hy.1,hx.1])) hu.le)

def Alive (p : Params) := ∃m,Strong p m ∧ Nonempty (Pair p m)

theorem Alive.valid (h : Alive p) : model p∈U := h.choose_spec.2.some.valid h.choose_spec.1

theorem normalize (h : Ends r m n) (hf : r.make∈U) (hm : sizes r.make m=(3,2)) :
    ∃p,Alive p ∧ JoinedIn U r.make (model p) := by
  obtain ⟨hb,ht,hn,_⟩ := Parity.two_one h hf hm
  obtain ⟨w⟩ := Tests.roots (p:=r) (mul_pos (mul_pos hb (show 0<1+2*r.q by linarith only [h.lo])) h.offset)
  let p := w.params
  have ha : Bay p := by
    refine ⟨h.lo,sub_pos.mpr h.hi,div_pos w.hr w.hs,?_⟩
    change 1+4*(1-r.q)*(r.C/r.B^2)<0
    rw [show 1+4*(1-r.q)*(r.C/r.B^2)=(r.B^2+4*(1-r.q)*r.C)/r.B^2 by field_simp]
    exact div_neg_of_neg_of_pos h.gap (sq_pos_of_pos hb)
  let a := w.change.map m
  let b := w.change.map n
  have ho : 0<w.change.scale := inv_pos.mpr (mul_pos hb w.hs)
  have hh : 0<a.2 := Tests.Roots.mot w h.high
  have hl : b.2<0 := by unfold b;rw [w.ordinate];exact div_neg_of_neg_of_pos h.low w.hs
  have hv (v) : p.field.trace (w.change.map v)=w.change.scale*tr r.make v := by
    rw [Tests.Roots.scalar,show (Tests.chart r).field.trace v=tr r.make v by rw [←Tests.spec,field_trace]]
  have he : p.field.eval a=0 := w.change.equilibrium (by rw [←Tests.spec,field_eval];exact h.top)
  have hk (v : Plane) (he' : p.field.eval v=0) : v=a ∨ v=b := by
    obtain ⟨z,rfl⟩ := w.change.map.surjective v
    have hu := w.change.symm.equilibrium he'
    change (Tests.chart r).field.eval (w.change.map.symm (w.change.map z))=0 at hu
    rw [Homeomorph.symm_apply_apply,←Tests.spec,field_eval] at hu
    exact (h.list z hu).imp (congrArg _) (congrArg _)
  have hs : sizes (model p) a=(3,2) := by
    have hj := (sizes_scale w.change.nz r.make m).trans ((Ascend.push_model w).sizes_eq m)
    rw [Ascend.mat] at hj
    exact hj.symm.trans hm
  have hi : 2≤(p.field.nest a).encard := by rw [←spec];exact (congrArg Prod.snd hs).ge
  obtain ⟨t⟩ := pair he hh hi
  have hu : Below p := negative ha (fun v he' hy => by
    rw [(hk v he').resolve_left (fun h₁ => hh.not_gt (h₁ ▸ hy)),hv]; exact mul_neg_of_pos_of_neg ho hn)
  have hd : 0<p.field.det a := FourCycles.good_det (FourCycles.enclosed_good t.left.surrounds he)
  have ht' : p.field.trace a<0 := by rw [hv];exact mul_neg_of_pos_of_neg ho ht
  exact ⟨p,⟨a,⟨ha,hu,he,hh,hd,ht',fun v he' hy => (hk v he').resolve_right (fun e => hl.not_gt (e ▸ hy))⟩,⟨t⟩⟩,
    Two.from_model w hb hf⟩

theorem extract {x : Dual.Fields 1} (h : Pop x.val) (hn : sizes x.val 0=(3,2)) :
    ∃p,Alive p ∧ JoinedIn U x.val (-(model p)) := by
  obtain ⟨r,m,n,he,hf,hs,hj⟩ := Parity.pair h hn
  obtain ⟨p,hp,hu⟩ := normalize he hf hs
  exact ⟨p,hp,hj.trans (orient_joined (true,false) hu)⟩
end Chambers.Fence.Port