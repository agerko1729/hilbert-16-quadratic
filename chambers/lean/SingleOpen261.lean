import SingleGear261
import SingleLight261
open Set
noncomputable section
namespace Chambers.Twin.Branch.Mixed.Gear
open Chambers.Affine
variable {z : Gear}
theorem Live.gap (h : z.Live) : 0<z.gap := by unfold Gear.gap;linarith only [h.split,h.amp,sq_nonneg z.r]
theorem Live.land (h : z.Live) :
    ∃w c N s,Port.Cabin (z.data.form (-z.data.β)) w c N s ∧ w.A<0 := by
  have he : 2*(z.m/z.k)*(z.r/z.k)<z.a/z.B-1 := by
    have ht := h.k
    rw [←h.sqrt];field_simp
    rw [h.sqrt];linarith only [h.split]
  obtain ⟨w,c,N,s,hc,hp,hg⟩ := Port.open_split h.broad h.speed h.k he
  have hr : z.r*w.g<0 := by rw [div_mul_eq_mul_div] at hg;exact (div_neg_iff.mp hg).resolve_left (fun h' => h'.2.not_ge h.k.le) |>.1
  have hd : z.a/z.B+(z.r/z.k)^2-2*(z.m/z.k)*(z.r/z.k)=z.gap/z.B := by
    unfold Gear.gap;rw [←h.sqrt];field_simp [h.k.ne']
  rw [hd,←sub_div,div_div_div_cancel_right₀ h.amp.ne'] at hp
  have hs : w.A = z.shade*w.g/z.gap := by unfold Flank.Well.A shade;rw [hp];field_simp [h.gap.ne']
  refine ⟨w,c,N,s,by rw [h.model,wall_eq];exact hc,?_⟩
  rw [hs]
  apply div_neg_of_neg_of_pos _ h.gap
  have hx := mul_neg_of_pos_of_neg h.dark hr
  rw [mul_mul_mul_comm,←pow_two] at hx
  exact neg_of_mul_neg_right hx (sq_nonneg _)

theorem Live.clear (h : z.Live) (hf : Pair.Absent (z.data.form (-z.data.β)) (-1,0)) : z.data.Pure := by
  obtain ⟨w,c,N,s,hc,hg⟩ := h.land
  obtain ⟨_,_,hh,hq⟩ := hc.dark h.rail.good h.beta hg
  exact h.rail.confined h.angle h.beta hh hf hq

def Node (z : Gear) := 4*(z.a-z.B)≤z.d^2
theorem Live.node (h : z.Live) (hn : z.Node) :
    4*det (z.data.form (-z.data.β)) (-1,0)≤tr (z.data.form (-z.data.β)) (-1,0)^2 := by
  rw [Pair.index,Pair.rate]
  unfold data;dsimp
  have ha := h.a
  field_simp
  unfold Gear.Node at hn
  nlinarith only [hn,mul_le_mul_of_nonneg_left hn (sq_nonneg z.v)]
theorem Live.arrives (h : z.Live) (hn : z.Node) : JoinedIn Pair.mixed z.face stop := by
  obtain ⟨w,c,N,s,hc,hg⟩ := h.land
  obtain ⟨hi,ht,hh,hq⟩ := hc.dark h.rail.good h.beta hg
  have hu := h.node hn
  have he : w.Stream := by
    refine ⟨hi,ht,.inr ?_⟩
    have hp := hc.frame.eigenvalues (-1,0)
    rw [hc.other,Chambers.Node.neg_tr,Chambers.Node.neg_det,smul_tr,smul_det] at hp
    change 4*w.indexN≤tr (w.F w.seed) w.N^2
    rw [←hi.toWide.indexN,hp.2,←neg_sq (tr (w.F w.seed) w.N),hp.1,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg c)]
  exact (hc.carry h.rail.good (h.clear (Pair.no_focus hu)).inside).trans (stream he)
end Chambers.Twin.Branch.Mixed.Gear