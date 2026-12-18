import AscendEachPack261
import AscendEachCool261

/-! The matched-profile ray, including the double weak
    endpoint. There is strict clearance of the mixed arcs
    and of the remaining finite discriminant at the endpoint. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {b : FourCycles.Positive.Profile} {t r s : ℝ}

theorem Plank.flip (h : Plank p b) : Plank p.flipped b.flip := by
  refine ⟨h.toRepresents.flip,h.band.mirror,?_,?_⟩
  · change 1/p.A≤b.S/b.A
    rw [h.A];exact div_le_div_of_nonneg_right h.lower h.band.pos.le
  change 1≤b.ρ/b.A
  rw [h.A,le_div_iff₀ h.band.pos,one_mul]
  exact h.upper

theorem Plank.top (h : Plank p b) : 0≤p.R p.A := by
  rw [(Fence.Two.levels h.toRepresents).1,FourCycles.Positive.Profile.d,h.A]
  exact mul_nonneg (mul_nonneg b.u_pos.le (sub_nonneg.mpr h.upper)) (add_pos h.band.pos b.S_pos).le

theorem Plank.pack (h : Plank p b) (hc : Central p) : Tests.Pack p :=
  ⟨⟨b,h⟩,fun hy=>(h.short hc.1 _ hy).le,h.top⟩

theorem Plank.pure (h : Plank p b) (hc : Central p) : Pure (model p) := by
  have hh := hc.flip h.band.toLargerSide
  exact (h.pack hc).pure (h.flip.pack hh) (h.short hc.1) (h.flip.short hh.1)

theorem Plank.test (h : Plank p b) (hc : Central p) (ht : 0<p.R p.A) (he : OneEach.slack p=0) : Tests.Safe p := by
  refine ⟨ht,h.short hc.1,?_⟩
  rintro ⟨m,r,ha,hv,h₁⟩
  exact (show Alarm p m r from ⟨h.band,⟨b,h⟩,ha,hv,h₁.ge⟩).bounds.1.ne' he

theorem Plank.valid (h : Plank p b) (hc : Central p) (ht : 0<p.R p.A) (he : OneEach.slack p=0)
    (hr : ¬circuit (model p)) : model p∈U := by
  let w := h.band.toLargerSide
  have hh := hc.flip w
  have hf : 0<p.flipped.R p.flipped.A := by rw [flipped_top w,top_eq w he];exact div_pos ht (sq_pos_of_pos w.pos)
  have hg : OneEach.slack p.flipped=0 := by rw [slack_flip w,he,neg_zero,zero_div]
  exact (h.pack hc).valid (h.flip.pack hh) hr (h.test hc ht he) (h.flip.test hh hf hg)

theorem Plank.dry (h : Plank p b) (hc : Central p) (ht : p.R p.A=0) : ¬Nonempty (Flight p) := by
  obtain ⟨m,hm,hy⟩ := find_zero h.band.toLargerSide
  exact h.band.sink hm hy (below_trace (pure_well h.band.toLargerSide (h.pure hc) hm hy) ht.le)

def shape (p : Params) (a r s : ℝ) := fit p (lift p (a,r,s))

theorem represents (w : LargerSide p) {a : ℝ} (ha : 0<a) (hr : a≤r) (hs : 1≤s)
    (hh : B p*r*s≤a*J p) : ∃b,Plank (shape p a r s) b ∧ b.ρ=r ∧ b.S=s := by
  let v := (a,r,s)
  let q := shape p a r s
  have hw : LargerSide q := larger_fit w ha
  have hv : FourCycles.Positive.correction q 0<0 := by
    rw [show q=fit p (lift p v) from rfl,factors w.hp v ha,zero_sub,zero_add]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (neg_pos.mpr w.theta) (neg_neg_of_pos (ha.trans_le hr)))
      (zero_lt_one.trans_le hs)
  obtain ⟨b,hb⟩ := FourCycles.One.represented hw.pos hw.left (left_k hw) hw.theta hv
  let u : FourCycles.Positive.Profile := { b with ρ:=r,S:=s,ρ_pos:=ha.trans_le hr,S_pos:=zero_lt_one.trans_le hs }
  have he : FourCycles.Positive.Represents q u := by
    refine ⟨hb.q,hb.A,?_⟩
    intro y
    rw [show q=fit p (lift p v) from rfl,factors w.hp v ha,show -p.θ=u.u from hb.u_eq.symm]
  exact ⟨u,⟨he,Duets.band hw he hh,hr,hs⟩,rfl,rfl⟩

def matched (p : Params) (t : ℝ) := shape p p.A (p.A+t) (1+t)
def load (p : Params) (t : ℝ) := B p*(p.A+t)*(1+t)-p.A*J p

theorem load_zero (w : LargerSide p) : load p 0<0 := by
  simp only [load,add_zero,mul_one,sub_neg,mul_comm (B p)]
  exact mul_lt_mul_of_pos_left ((bounds w).2.1.trans (bounds w).2.2.1) w.pos

theorem matched_plank (w : LargerSide p) (ht : 0≤t) (hv : load p t≤0) :
    ∃b,Plank (matched p t) b ∧ slack (matched p t)=0 ∧ (matched p t).R p.A=b.u*t*(p.A+b.S) := by
  obtain ⟨b,hb,hr,hs⟩ := represents w w.pos (le_add_of_nonneg_right ht) (le_add_of_nonneg_right ht) (sub_nonpos.mp hv)
  change Plank (matched p t) b at hb
  have he : b.d=t := by rw [FourCycles.Positive.Profile.d,hr,hb.A];exact add_sub_cancel_left _ _
  have hf : b.s=t := by rw [FourCycles.Positive.Profile.s,hs];exact add_sub_cancel_left _ _
  refine ⟨b,hb,by rw [hb.slack,he,hf,sub_self,mul_zero],?_⟩
  exact he ▸ (Fence.Two.levels hb.toRepresents).1

theorem matched_clear (w : LargerSide p) (hc : Central p) :
    ∀ᶠf in 𝓝 (model (matched p 0)),¬circuit f := by
  obtain ⟨b,hb,he,hv⟩ := matched_plank w le_rfl (load_zero w).le
  let r := matched p 0
  have hr := hb.band.toLargerSide
  have h₀ : r.R r.A=0 := by change r.R p.A=0;rw [hv,mul_zero,zero_mul]
  have h₁ : r.flipped.R r.flipped.A=0 := by rw [flipped_top hr,top_eq hr he,h₀,zero_div]
  have hp := hb.pure hc
  apply Limit.simple_no_circuit (fun _ h=>(hp _ h).ne') hr.infinity
  exact fun h=>(hr.circuit_emits hp h).elim (hb.dry hc h₀) (hb.flip.dry (hc.flip w) h₁)

end Chambers.Ascend.Duets.OneEach