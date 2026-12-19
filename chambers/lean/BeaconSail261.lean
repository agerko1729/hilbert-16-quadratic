import BeaconLevers261

open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
open Ascend Ascend.Basin Ascend.Basin.Vale
open FourCycles.One.Stable (Cross)
open Sct.Jump.Wire.Flex (Panel)
open ChamberRight (Homoclinic)
open ChamberLoopGeometry (Data)
open ChamberNegativeAction (result direction)
variable {c:Homoclinic p} {a:Patch→Plane} {Γ:Orbit} {m:Plane} {P:ℝ→ℝ}

def Y (p:Params):=Sct.Jump.Wire.vector (direction p 0 0)
def J:=Sct.Jump.Wire.vector ChamberTimeIntegral.jDir
def pack (p:Params) (t b y j:ℝ):=t • Y p+Sct.Jump.Wire.Fresh.vector ⟨b,y,j⟩
def sail (p:Params) (F:Patch→L[ℝ]ℝ) (w:ℝ→ℝ):=
    ∃ r> (0:ℝ),∀ t b y j:ℝ,r*F (pack p t b y j)=t*result p w+b*variance p.q w+y*mean p.q w+j*total p.q w

theorem evalRow.extend {F:Patch→L[ℝ]ℝ} (hg:evalRow F p.q w) (ht:0<total p.q w)
    (he:F (Y p)/F J=result p w/total p.q w):sail p F w:=by
  obtain ⟨r,hr,h⟩:=hg
  have hj:r*F J=total p.q w:=by
    have k:=h ⟨0,0,1⟩
    change r*F J=0*_+0*_+1*_ at k
    simpa only [zero_mul,one_mul,zero_add] using k
  have hn:F J≠0:=(pos_of_mul_pos_right (hj.symm ▸ ht) hr.le).ne'
  rw [div_eq_div_iff hn ht.ne',←hj] at he
  have hd:r*F (Y p)=result p w:=mul_right_cancel₀ hn (by linarith only [he])
  refine ⟨r,hr,fun t b y j=>?_⟩
  rw [pack,map_add,map_smul,smul_eq_mul]
  linear_combination t*hd+h ⟨b,y,j⟩

theorem reading_Y (d:Data Γ c) (hi:Index p) (ha:Pin p m a) (hc:Cross p m x)
    (hs:FourCycles.launch m x∈Γ) (hr:ReturnAt p.field Γ P s) (hn:deriv P s=1):
    ∃ K> (0:ℝ),∀ X:ChamberTimeIntegral.Column,
          ChamberTimeIntegral.orbit d X=K*input p a x (Sct.Jump.Wire.vector X):=by
  obtain ⟨s,hs⟩:=d.same.symm ▸ hs
  refine ⟨Sct.Jump.Wire.Period.weight d s*(p.field.eval (FourCycles.launch m x)).2,
    mul_pos (Real.exp_pos _) (Variation.launch_positive hc.zero hc.pos hc.ray.pos),fun X=>?_⟩
  let M:=a ∘ Sct.Jump.Wire.walk (code p) X
  have hz:M 0=m:=by simp [M,ha.point]
  have hq:ContDiffAt ℝ 2 (Sct.Jump.Wire.walk (code p) X) 0:=by unfold Sct.Jump.Wire.walk;fun_prop
  have hd:ContDiffAt ℝ 2 M 0:=by
    have hm:AnalyticAt ℝ a (Sct.Jump.Wire.walk (code p) X 0):=by simpa using ha.smooth
    exact hm.contDiffAt.comp 0 hq
  obtain ⟨T,⟨b⟩⟩:=Sct.Jump.Wire.Period.build (u:=d) (s:=s) (M:=M) (x:=x) (by rwa [hz]) hd
    (by rw [hz];exact hc.zero) (by rw [hz];exact hc.ray) (by rw [hz];exact hc.fix) X
  rw [b.derivative (rate_at ha hc X) hr hn,hs,original hi ha hc X]
  ring

theorem sails (d:Data Γ c) (hp:Range p) (hi:Index p) (hθ:0≤p.θ) (hal:0<p.α) (hc':0<p.C) (hb:0<p.β)
    (ha:Pin p m a) (hc:Cross p m x) (hs:FourCycles.launch m x∈Γ)
    (hr:ReturnAt p.field Γ P s) (hn:deriv P s=1) (H:Panel (code p) c):
    sail p (input p a x) d.orbit ∧ sail p (fderiv ℝ H.gap (code p)) d.loop:=by
  obtain ⟨_,_,ht,ht',_⟩:=ChamberNegativeRank.pair d hp.lower hp.upper hθ hal hr hn
  obtain ⟨K,hK,h⟩:=reading_Y d hi ha hc hs hr hn
  have i:=ChamberNegativeAction.periodic d hp.lower hp.upper hr hn
  obtain ⟨_,hg,o⟩:=ChamberNegativeAction.single c hp.lower hp.upper hc' hal.le hb
  have he:ChamberMassBridge.signed c hg=d.loop:=by
    funext y; unfold ChamberMassBridge.signed ChamberBranches.Fits.signed;rw [one_mul];rfl
  rw [he] at o
  constructor
  · apply (read_in d hp hi ha hc hs hr hn).extend ht
    have hz:=i.value_eq 0 0
    simpa only [ChamberTimeIntegral.slope,h,mul_div_mul_left _ _ hK.ne',zero_mul,add_zero,Y,J] using hz
  have g:=read_out hp d.hp (ChamberBranches.negative_loop d hp.lower hp.upper hθ hal hr hn zero_lt_one) H
  simp only [one_mul] at g
  apply g.extend ht'
  unfold Y J
  have h₀ (X:ChamberTimeIntegral.Column):fderiv ℝ H.gap (code p) (Sct.Jump.Wire.vector X)=ChamberEndpointVariation.outer c X:=H.measure X
  rw [h₀,h₀]
  have hz:=o.value_eq 0 0
  unfold ChamberEndpointVariation.outer
  rw [div_div_div_cancel_right₀ (ChamberLoopGeometry.bottom c).ne']
  simpa only [ChamberTimeIntegral.slope,zero_mul,add_zero] using hz

end Chambers.Rock.Beacon
