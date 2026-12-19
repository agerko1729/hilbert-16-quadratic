import HingeBeam261
import SkiesHavenBare261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {T R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
def Inlet (f:Coeff):=∃y,Bare f 0 y
theorem Land.watch (h:Land f) (ht:0<tr f 0) (hp:Inlet f):Down f 0:=by
  obtain ⟨y,hy,hp,hq⟩:=hp
  obtain ⟨a,hf⟩:=(h.guide ht).falls hy hq hp
  exact ⟨_,_,hf⟩
theorem Inlet.stays (hp:Inlet f) (h:Land f) (he:tr f 0=0):∀ᶠg in 𝓝 f,Pinned g→Inlet g:=by
  obtain ⟨y,hp⟩:=hp
  have ht:ContinuousAt (fun g:Coeff=>(g,(0:Plane))) f:=by fun_prop
  exact (ht.eventually (hp.stays h.axis.zero he h.room.det)).mono (fun _ hk hj=>⟨y,hk hj.1⟩)
theorem Land.move (h:Land f) (ht:0≤tr f 0) (hp:Inlet f):Active f:=by
  rcases ht.eq_or_lt with he|ht
  swap
  · exact h.active ht.le (h.watch ht hp)
  refine ⟨h,he.le,?_⟩
  intro d hd T hT
  have hz:Tendsto (leg f 1 d) (𝓝 0) (𝓝 f):=by simpa only [leg,base] using hT.cont.tendsto 0
  obtain ⟨s,hs,hk⟩:=(((hz.eventually (hp.stays h he.symm)).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hT.pos)).exists
  have hl:=hT.land _ (Ioo_subset_Icc_self hk)
  exact ⟨_,Ioo_subset_Icc_self hk,hl.watch (hT.strong _ ⟨hk.1,hk.2.le⟩) (hs hl.pin)⟩

def bottom (f:Coeff) (d:ℝ):= -tr f 0/rate f 0 (vec f (-1)) d
theorem last_neg (h:Land f) (ht:0<tr f 0) (hd:0≤d):bottom f d<0:=
  div_neg_of_neg_of_pos (neg_neg_of_pos ht) (rise h hd)
theorem bottom_eq (h:Land f) (hd:0≤d):tr (leg f (-1) d (bottom f d)) 0=0:=by
  rw [leg,tr_eq,bottom,div_mul_cancel₀ _ (rise h hd).ne',add_neg_cancel]
theorem higher (h:Land f) (ht:0<tr f 0) (hd:0≤d):bottom f 0≤bottom f d:=by
  have ha:=h.direct (0,1) (by simp)
  simp [spin,wedge,act] at ha
  have hv:rate f 0 (vec f (-1)) 0≤rate f 0 (vec f (-1)) d:=by
    unfold rate;rw [zero_mul,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hd (by linarith only [ha,h.axis.2.2]))
  unfold bottom
  rw [div_le_div_iff₀ (rise h le_rfl) (rise h hd)]
  exact mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr ht.le)
theorem lower_warm (h:Land f) (hd:0≤d) (hs:bottom f d≤s):0≤tr (leg f (-1) d s) 0:=by
  have he:=bottom_eq h hd
  rw [leg,tr_eq] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right hs (rise h (k:= -1) hd).le]
theorem lower (h:Land f) (ht:0<tr f 0) (hu:t∈Icc (bottom f 0) 0):Land (leg f (-1) 0 t):=by
  apply still h isPreconnected_Icc ⟨(last_neg h ht le_rfl).le,le_rfl⟩ (by norm_num) _ hu
  intro u hu
  refine ⟨by rw [neg_neg];exact mul_nonpos_of_nonpos_of_nonneg hu.2 (signs h).1.le,lower_warm h le_rfl hu.1,?_⟩
  rw [leg,tr_eq]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hu.2 (rise h le_rfl).le)).trans_lt (sizesF h).2.2

end Chambers.Hinge
